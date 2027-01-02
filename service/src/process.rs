use std::{ffi::OsString, fs, future::Future, io, path::Path, process::ExitCode};

use sungma_check::{HeadReader, NameReader, ReadError, ReaderFactory};
use tokio::runtime::Builder;
use tracing::level_filters::LevelFilter;
use tracing_appender::non_blocking::WorkerGuard;
use tracing_subscriber::{Layer, filter::Targets, fmt, layer::SubscriberExt};

use crate::{
    Store, leave_out_panic_text, open, serve,
    settings::{LogFormat, Settings},
    system::SystemClock,
    tokens::HttpFetcher,
};

const SILENT: [&str; 3] = ["axum", "hyper", "reqwest"];

#[must_use]
pub fn log_filter() -> Targets {
    let ours = Targets::new()
        .with_default(LevelFilter::WARN)
        .with_target("sungma_check_service", LevelFilter::INFO);
    SILENT.into_iter().fold(ours, |filter, target| {
        filter.with_target(target, LevelFilter::OFF)
    })
}

fn log_to_standard_output(format: LogFormat) -> Result<WorkerGuard, String> {
    let (writer, guard) = tracing_appender::non_blocking(io::stdout());
    let lines = fmt::layer().with_writer(writer).with_ansi(false);
    let lines = match format {
        LogFormat::Json => lines
            .json()
            .flatten_event(true)
            .with_current_span(false)
            .with_span_list(false)
            .with_filter(log_filter())
            .boxed(),
        LogFormat::Text => lines.with_filter(log_filter()).boxed(),
    };
    let subscriber = tracing_subscriber::registry().with(lines);
    tracing::subscriber::set_global_default(subscriber)
        .map_err(|error| format!("cannot set up the log: {error}"))?;
    Ok(guard)
}

#[cfg(unix)]
fn stop_signal() -> io::Result<impl Future<Output = ()>> {
    use tokio::signal::unix::{SignalKind, signal};

    let mut terminate = signal(SignalKind::terminate())?;
    let mut interrupt = signal(SignalKind::interrupt())?;
    Ok(async move {
        tokio::select! {
            _ = terminate.recv() => {}
            _ = interrupt.recv() => {}
        }
    })
}

#[cfg(windows)]
fn stop_signal() -> io::Result<impl Future<Output = ()>> {
    let mut interrupt = tokio::signal::windows::ctrl_c()?;
    Ok(async move {
        interrupt.recv().await;
    })
}

pub fn run<H, N, F>(
    arguments: impl IntoIterator<Item = OsString>,
    store: impl FnOnce() -> Result<Store<H, N, F>, ReadError>,
) -> ExitCode
where
    H: HeadReader + Clone + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
{
    let mut arguments = arguments.into_iter();
    let (Some(path), None) = (arguments.next(), arguments.next()) else {
        eprintln!("usage: sungma-check <settings file>");
        return ExitCode::from(2);
    };
    start(Path::new(&path), store).unwrap_or_else(|problem| {
        eprintln!("sungma-check: {problem}");
        ExitCode::FAILURE
    })
}

fn start<H, N, F>(
    path: &Path,
    store: impl FnOnce() -> Result<Store<H, N, F>, ReadError>,
) -> Result<ExitCode, String>
where
    H: HeadReader + Clone + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
{
    let text = fs::read_to_string(path)
        .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    let settings = Settings::from_toml(&text)
        .map_err(|problems| format!("{} is not valid:\n{problems}", path.display()))?;
    let runtime = Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|error| format!("cannot start: {error}"))?;
    let (store, opened, fetcher, stop) = runtime.block_on(async {
        let store = store().map_err(|error| format!("cannot make the store: {error}"))?;
        let opened = open(&settings).await?;
        let fetcher = HttpFetcher::new(&settings.tokens).map_err(|error| error.to_string())?;
        let stop = stop_signal().map_err(|error| format!("cannot wait for signals: {error}"))?;
        Ok::<_, String>((store, opened, fetcher, stop))
    })?;
    let guard = log_to_standard_output(settings.log_format)?;
    leave_out_panic_text();
    settings.log_at_start();
    let served = runtime.block_on(serve(&settings, store, opened, fetcher, SystemClock, stop));
    runtime.shutdown_background();
    drop(guard);
    Ok(served.map_or(ExitCode::FAILURE, |()| ExitCode::SUCCESS))
}
