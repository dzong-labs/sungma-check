use sungma_check::{
    CheckError, Decision, Name, NamedResource, NamedSubject, NamedSubjectset, Question,
    ResourceName, Revision,
};

use crate::{Answer, Request};

pub type Checked = Result<Decision, CheckError>;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Unasked {
    NotLive(Revision),
    Unread(CheckError),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Filtered {
    Checked(Checked),
    Unasked(Unasked),
}

impl Filtered {
    pub(crate) fn failure(&self) -> Option<&CheckError> {
        match self {
            Self::Checked(result) => result.as_ref().err(),
            Self::Unasked(Unasked::NotLive(_)) => None,
            Self::Unasked(Unasked::Unread(error)) => Some(error),
        }
    }

    pub(crate) fn stops(&self) -> Option<Answer> {
        let answer = match self {
            Self::Checked(result) => Answer::of(result),
            Self::Unasked(Unasked::NotLive(_)) => Answer::Refused,
            Self::Unasked(Unasked::Unread(error)) => Answer::from(error),
        };
        match answer {
            Answer::Member(_) => None,
            Answer::NotMember(_) | Answer::Refused => Some(Answer::Refused),
            Answer::Error { .. } => Some(answer),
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
