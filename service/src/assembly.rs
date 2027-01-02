use std::{
    fs::{File, OpenOptions},
    future::{Future, pending},
    io::{self, Read, Seek, SeekFrom, Write},
    net::SocketAddr,
    path::Path,
    sync::Arc,
};

use sungma_check::{Closures, HeadReader, NameReader, ReaderFactory};
use tokio::{net::TcpListener, sync::watch, time::timeout};

use crate::{
    Clock, Refusals, Service,
    eventing::{JsonLines, RandomTraceIds, Recorder},
    http::{Limiter, Sources, health_router, router},
    log,
    server::{Listen, Served, accept},
    settings::Settings,
    system::{RandomIds, this_process},
    tokens::{KeyFetcher, Validator},
};

pub struct Store<H, N, F> {
    pub head: H,
    pub names: N,
    pub factory: F,
}

pub struct Opened<L = TcpListener> {
    pub events: JsonLines,
    pub refused_events: JsonLines,
    pub check: L,
    pub health: Option<L>,
    pub address: SocketAddr,
    pub health_address: Option<SocketAddr>,
}

struct Synced(File);

impl Write for Synced {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.sync_data()
    }
}

struct Appended {
    file: File,
    cut_short: bool,
}

fn ends_cut_short(file: &mut File) -> io::Result<bool> {
    let held = file.metadata()?;
    if !held.is_file() || held.len() == 0 {
        return Ok(false);
    }
    file.seek(SeekFrom::End(-1))?;
    let mut last = [0];
    file.read_exact(&mut last)?;
    Ok(last != *b"\n")
}

fn appended(name: &str, path: &Path) -> Result<Appended, String> {
    let open = || -> io::Result<Appended> {
        let mut file = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(path)?;
        let cut_short = ends_cut_short(&mut file)?;
        #[cfg(unix)]
        {
            let directory = path
                .parent()
                .filter(|parent| !parent.as_os_str().is_empty());
            File::open(directory.unwrap_or(Path::new(".")))?.sync_all()?;
        }
        Ok(Appended { file, cut_short })
    };
    open().map_err(|error| {
        format!(
            "cannot open {name} {} to read and append: {error}",
            path.display()
        )
    })
}

fn same_file(one: &Path, other: &Path) -> io::Result<bool> {
    Ok(one.canonicalize()? == other.canonicalize()?)
}

fn writing(events: Appended) -> Result<JsonLines, String> {
    JsonLines::resuming(Synced(events.file), events.cut_short)
        .map_err(|error| format!("cannot write events: {error}"))
}

async fn bound(name: &str, address: SocketAddr) -> Result<(TcpListener, SocketAddr), String> {
    let listening = async {
        let listener = TcpListener::bind(address).await?;
        let address = listener.local_addr()?;
        io::Result::Ok((listener, address))
    };
    listening
        .await
        .map_err(|error| format!("cannot listen on {name} {address}: {error}"))
}

pub async fn open(settings: &Settings) -> Result<Opened, String> {
    let (events_path, refused_path) = (&settings.events_file, &settings.refused_events_file);
    let events = appended("events_file", events_path)?;
    let refused = appended("refused.events_file", refused_path)?;
    if same_file(events_path, refused_path)
        .map_err(|error| format!("cannot compare the events files: {error}"))?
    {
        return Err("refused.events_file must not be the same file as events_file".into());
    }
    let (check, address) = bound("listen", settings.listen).await?;
    let health = match settings.health_listen {
        Some(address) => Some(bound("health_listen", address).await?),
        None => None,
    };
    Ok(Opened {
        events: writing(events)?,
        refused_events: writing(refused)?,
        check,
        health_address: health.as_ref().map(|(_, address)| *address),
        health: health.map(|(listener, _)| listener),
        address,
    })
}

pub async fn serve<H, N, F, K, C, L>(
    settings: &Settings,
    store: Store<H, N, F>,
    opened: Opened<L>,
    fetcher: K,
    clock: C,
    stop: impl Future<Output = ()>,
) -> Result<(), &'static str>
where
    H: HeadReader + Clone + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Clone + Send + Sync + 'static,
    L: Listen,
{
    let origin = this_process();
    let head = store.head.clone();
    let closures = Closures::new(store.head, store.names, store.factory, settings.depth_limit);
    let recorder = Arc::new(Recorder::new(
        opened.events,
        clock.clone(),
        RandomIds,
        origin.clone(),
        settings.event_wait,
    ));
    let refused_recorder = Recorder::new(
        opened.refused_events,
        clock.clone(),
        RandomIds,
        origin,
        settings.event_wait,
    );
    let validator = Arc::new(Validator::new(
        settings.tokens.clone(),
        fetcher,
        clock.clone(),
    ));
    let refusals = Arc::new(Refusals::new(
        refused_recorder,
        clock.clone(),
        RandomTraceIds,
        settings.refused,
    ));
    let checking = router(
        Arc::new(Service::new(closures, Arc::clone(&recorder))),
        Arc::clone(&validator),
        Arc::new(Limiter::new(settings.rate_limit.clone(), clock.clone())),
        Arc::clone(&refusals),
        settings.address_header.clone(),
        settings.request_wait,
        Sources {
            clock,
            ids: RandomIds,
            trace_ids: RandomTraceIds,
        },
    );
    let health = health_router(head, Arc::clone(&validator), recorder, settings.health_wait);
    let (checking, health) = match opened.health {
        Some(listener) => (checking, Some((listener, health))),
        None => (checking.merge(health), None),
    };

    let (stop_accepting, stopping) = watch::channel(());
    let served = |router| Served {
        router,
        request_wait: settings.request_wait,
        stopping: stopping.clone(),
    };
    log::listening(opened.address, opened.health_address);
    let mut renewing = tokio::spawn(async move { validator.keep_renewed().await });
    let counted = Arc::clone(&refusals);
    let mut counting = tokio::spawn(async move { counted.keep_counting().await });
    let mut accepting = tokio::spawn(accept(opened.check, served(checking)));
    let health = health.map(|(listener, router)| (listener, served(router)));
    let mut accepting_health = tokio::spawn(async move {
        match health {
            Some((listener, served)) => accept(listener, served).await,
            None => pending().await,
        }
    });
    drop(stopping);

    let ended = tokio::select! {
        () = stop => None,
        _ = &mut renewing => Some("renewing the signing keys"),
        _ = &mut counting => Some("counting the refused requests"),
        _ = &mut accepting => Some("accepting connections"),
        _ = &mut accepting_health => Some("accepting connections for health"),
    };
    if let Some(task) = ended {
        log::task_ended(task);
    }
    log::stopping();
    let _ = stop_accepting.send(());
    if timeout(settings.stop_wait, stop_accepting.closed())
        .await
        .is_err()
    {
        log::still_in_flight();
    }
    let _ = tokio::spawn(async move { refusals.record_counts().await }).await;
    renewing.abort();
    counting.abort();
    log::stopped();
    ended.map_or(Ok(()), Err)
}
