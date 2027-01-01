use time::OffsetDateTime;

pub trait Clock {
    fn now(&self) -> OffsetDateTime;
}
