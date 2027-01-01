use std::sync::Arc;

use sungma_check::{Closures, HeadReader, NameReader, ReaderFactory};

use crate::{
    Answer, Answered, Filtered, Request, RequestRecord,
    eventing::{Clock, EventStore, Origin, Recorder, UniqueIds},
    filter::asks_checker,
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

    pub async fn answer(&self, request: Request) -> Answered {
        let filter = self.filter(&request).await;
        let (answer, failure, result) = match filter.stops() {
            Some(answer) => (answer, filter.failure().cloned(), None),
            None => {
                let result = self.closures.probe(&request.question).await;
                let failure = result.as_ref().err().cloned();
                (Answer::of(&result), failure, Some(result))
            }
        };
        let trace_id = request.trace_id;
        let record = RequestRecord {
            request,
            filter,
            result,
        };
        match self.recorder.record(trace_id, record).await {
            Ok(()) => Answered {
                answer,
                failure,
                unrecorded: None,
            },
            Err(error) => Answered {
                answer: answer.unrecorded(),
                failure,
                unrecorded: Some(error),
            },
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
