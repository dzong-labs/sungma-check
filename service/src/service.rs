use std::sync::Arc;

use sungma_check::{Closures, HeadReader, NameReader, ReaderFactory, Revision};

use crate::{
    Answer, Answered, Checked, Filtered, Request, RequestRecord, Unasked,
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

struct Served {
    filter: Option<Filtered>,
    result: Option<Checked>,
    answer: Answer,
}

impl Served {
    fn checked(filter: Option<Filtered>, result: Checked) -> Self {
        let answer = Answer::of(&result);
        Self {
            filter,
            result: Some(result),
            answer,
        }
    }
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
        let Served {
            filter,
            result,
            answer,
        } = self.serve(&request).await;
        let failure = match &result {
            Some(result) => result.as_ref().err(),
            None => filter.as_ref().and_then(Filtered::failure),
        }
        .cloned();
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

    async fn serve(&self, request: &Request) -> Served {
        let question = &request.question;
        let revision = match self.closures.revision(question.floor).await {
            Ok(revision) => revision,
            Err(error) => return Served::checked(None, Err(error)),
        };
        let filter = self.filter(request, revision).await;
        if let Some(answer) = filter.stops() {
            return Served {
                filter: Some(filter),
                result: None,
                answer,
            };
        }
        let result = self.closures.probe_at(question, revision).await;
        Served::checked(Some(filter), result)
    }

    async fn filter(&self, request: &Request, revision: Revision) -> Filtered {
        let set = &request.question.set;
        let (namespace, relation) = (&set.resource.namespace, &set.relation);
        match self.closures.epoch_at(namespace, relation, revision).await {
            Ok(Some(epoch)) => {
                let question = asks_checker(request, epoch);
                Filtered::Checked(self.closures.probe_at(&question, revision).await)
            }
            Ok(None) => Filtered::Unasked(Unasked::NotLive(revision)),
            Err(error) => Filtered::Unasked(Unasked::Unread(error)),
        }
    }
}
