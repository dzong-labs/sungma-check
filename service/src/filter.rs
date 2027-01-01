use sungma_check::{
    CheckError, Decision, Name, NamedResource, NamedSubject, NamedSubjectset, Question,
    ResourceName, Revision, Verdict,
};

use crate::{Answer, Request};

pub type Checked = Result<Decision, CheckError>;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Filtered {
    Checked { epoch: Revision, result: Checked },
    NotLive(Revision),
    Unread(CheckError),
}

impl Filtered {
    pub(crate) fn failure(&self) -> Option<&CheckError> {
        match self {
            Self::Checked { result, .. } => result.as_ref().err(),
            Self::NotLive(_) => None,
            Self::Unread(error) => Some(error),
        }
    }

    pub(crate) fn stops(&self) -> Option<Answer> {
        match self {
            Self::Checked {
                result:
                    Ok(Decision {
                        verdict: Verdict::Member(_),
                        ..
                    }),
                ..
            } => None,
            _ => Some(self.failure().map_or(Answer::Refused, Answer::from)),
        }
    }
}

fn check_resource(set: &NamedSubjectset, epoch: Revision) -> ResourceName {
    let namespace = set.resource.namespace.as_str();
    let relation = set.relation.as_str();
    ResourceName::new(format!("{namespace}/{relation}@{}", epoch.0))
}

pub(crate) fn asks_checker(request: &Request, epoch: Revision) -> Question {
    Question {
        set: NamedSubjectset {
            resource: NamedResource {
                namespace: Name::new("sungma.check"),
                id: check_resource(&request.question.set, epoch),
            },
            relation: Name::new("checker"),
        },
        subject: NamedSubject::Identity(request.caller.identity.clone()),
        floor: None,
    }
}
