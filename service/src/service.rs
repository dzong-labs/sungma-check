use std::sync::Arc;

use sungma_check::{Closures, HeadReader, NameReader, ReaderFactory};

use crate::{
    Answer, Clock, Filtered, RefusedRequest, Request, RequestRecord,
    eventing::{EventStore, Origin, Recorder, TraceId, UniqueIds},
    filter::asks_checker,
    log,
};

#[must_use]
pub fn origin(node: String, process: String) -> Origin {
    Origin {
        service: env!("CARGO_PKG_NAME").into(),
        version: env!("CARGO_PKG_VERSION").into(),
        node,
        process,
    }
}

pub struct Service<H, N, F, E, C, I> {
    closures: Closures<H, N, F>,
    recorder: Arc<Recorder<E, C, I>>,
}

impl<H, N, F, E, C, I> Service<H, N, F, E, C, I>
where
    H: HeadReader + Sync,
    N: NameReader + Sync,
    F: ReaderFactory + Sync,
    E: EventStore<RequestRecord> + Sync,
    C: Clock + Sync,
    I: UniqueIds + Sync,
{
    pub fn new(closures: Closures<H, N, F>, recorder: Arc<Recorder<E, C, I>>) -> Self {
        Self { closures, recorder }
    }

    pub async fn answer(&self, request: Request) -> Answer {
        let id = request.id.clone();
        let trace_id = request.trace_id;
        let filter = self.filter(&request).await;
        if let Some(failure) = filter.failure() {
            log::check_failed(&id, trace_id, "filter_check", failure);
        }
        let (answer, result) = match filter.stops() {
            Some(answer) => (answer, None),
            None => {
                let result = self.closures.probe(&request.question).await;
                if let Err(failure) = &result {
                    log::check_failed(&id, trace_id, "question_check", failure);
                }
                (Answer::of(&result), Some(result))
            }
        };
        let record = RequestRecord {
            request,
            filter,
            result,
        };
        match self.recorder.record(trace_id, record).await {
            Ok(()) => answer,
            Err(error) => {
                log::failed(&id, trace_id, "event", &error.0);
                answer.unrecorded()
            }
        }
    }

    pub(crate) async fn refused(&self, trace_id: TraceId, refused: RefusedRequest)
    where
        E: EventStore<RefusedRequest> + Send + Sync + 'static,
        C: Send + 'static,
        I: Send + 'static,
    {
        let id = refused.request.id.clone();
        let recorder = Arc::clone(&self.recorder);
        let recording = async move { recorder.record(trace_id, refused).await };
        match tokio::spawn(recording).await {
            Ok(Ok(())) => {}
            Ok(Err(error)) => log::failed(&id, trace_id, "event", &error.0),
            Err(_) => log::panicked(&id, trace_id),
        }
    }

    async fn filter(&self, request: &Request) -> Filtered {
        let set = &request.question.set;
        match self
            .closures
            .epoch(&set.resource.namespace, &set.relation)
            .await
        {
            Ok(live) => match live.epoch {
                Some(epoch) => {
                    let question = asks_checker(request, epoch);
                    let result = self.closures.probe(&question).await;
                    Filtered::Checked { epoch, result }
                }
                None => Filtered::NotLive(live.revision),
            },
            Err(error) => Filtered::Unread(error),
        }
    }
}
