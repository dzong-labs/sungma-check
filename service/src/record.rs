use crate::{Checked, Filtered, Request};

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RequestRecord {
    pub request: Request,
    pub filter: Option<Filtered>,
    pub result: Option<Checked>,
}
