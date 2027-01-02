mod written;

use std::panic;

use sungma_check_service::leave_out_panic_text;
use written::{TestResult, Written, at};

struct Holds(bool);

#[test]
fn a_panic_is_logged_with_where_it_was_and_without_its_text() -> TestResult {
    let (logs, _guard) = Written::capture();
    let usual = panic::take_hook();
    leave_out_panic_text();
    let holds = Holds(false);
    let caught = panic::catch_unwind(move || assert!(holds.0, "sent-panic-text"));
    panic::set_hook(usual);
    assert!(caught.is_err());
    let entries = logs.entries()?;
    let [entry] = entries.as_slice() else {
        return Err(format!("not one entry: {entries:?}").into());
    };
    assert_eq!(at(entry, "/level"), "ERROR");
    assert_eq!(at(entry, "/message"), "a thread panicked");
    assert!(
        at(entry, "/file")
            .as_str()
            .is_some_and(|file| file.ends_with("panic_hook.rs"))
    );
    assert!(at(entry, "/line").as_u64().is_some_and(|line| line > 0));
    assert!(!logs.text().contains("sent-panic-text"));
    Ok(())
}
