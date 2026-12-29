#![forbid(unsafe_code)]

use clap::Parser;
use gateprobes_rust_lean::cli::{run_from_cli, Cli};
use std::process::ExitCode;

fn main() -> ExitCode {
    run_from_cli(Cli::parse())
}
