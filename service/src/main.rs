use std::{env, process::ExitCode};

use sungma_check_service::{run, sample};

fn main() -> ExitCode {
    run(env::args_os().skip(1), sample::store)
}
