//! Goldbach's JSON Lines adapter to the pinned public Leck SDK.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use leck::{
    GoalLimits, Inputs, InspectionResult, PinnedImports, PreparedModules, Session, SessionConfig,
    TargetReplay, VerifyRequest,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::num::NonZeroUsize;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

#[derive(Parser)]
struct Args {
    #[arg(long)]
    requests: PathBuf,
    #[arg(
        long,
        required_unless_present = "warm_imports",
        conflicts_with = "warm_imports"
    )]
    authority: Option<PathBuf>,
    #[arg(long)]
    warm_imports: Option<PathBuf>,
    #[arg(long, requires_all = ["warm_imports", "snapshot_id"])]
    readonly_imports: Option<PathBuf>,
    #[arg(long, requires = "readonly_imports")]
    snapshot_id: Option<String>,
    #[arg(long)]
    toolchain_dir: PathBuf,
    #[arg(long, default_value = "/request")]
    input_dir: PathBuf,
    #[arg(long, default_value = "1")]
    jobs: NonZeroUsize,
    #[arg(long, default_value = "1")]
    threads_per_module: NonZeroUsize,
    store: PathBuf,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Check,
    Refute,
    Reduce,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Submission {
    id: String,
    theorem: String,
    kind: Kind,
    #[serde(default)]
    goal_limits: GoalLimits,
}

fn verify_request(inputs: PreparedModules, args: &Args) -> VerifyRequest {
    VerifyRequest {
        inputs: Inputs::PreparedModules(inputs),
        artifact_dir: args.store.clone(),
        jobs: args.jobs.get(),
        threads_per_module: args.threads_per_module.get(),
        target_replay: TargetReplay::Fresh,
        output: None,
        worker: None,
    }
}

fn incomplete(stage: &str, code: &str, error: &anyhow::Error) -> Value {
    let reason: String = format!("{error:#}").chars().take(1000).collect();
    json!({"report": {"outcome": "incomplete", "stage": stage, "code": code, "reason": reason}, "pinned_imports": 0})
}

fn judge(
    session: &mut Session,
    pin: Option<&PinnedImports>,
    args: &Args,
    sub: Submission,
) -> Result<Value> {
    let prepared = PreparedModules::read(&args.input_dir.join("modules.json"))?;
    ensure!(
        prepared.targets.as_slice() == [sub.theorem.as_str()],
        "registered target mismatch"
    );
    let statement = fs::read_to_string(args.input_dir.join("expected"))?;
    let goal_started = Instant::now();
    // Each request can reuse the same worker; restore the default for the next default request.
    session.set_goal_limits(sub.goal_limits)?;
    let parent = match session.prepare_goal(&statement) {
        Ok(goal) => goal,
        Err(error) => return Ok(incomplete("goal", "reference_goal_error", &error)),
    };
    let goal_ms = goal_started.elapsed().as_millis();
    let mut policy = json!({"kind": sub.kind});
    // The SDK freezes an elaborated goal object. Its identity includes that
    // object's digest as well as its source index. Return the issued handle.
    let mut row = json!({"reference_goal": parent.key(), "reference_source": parent.source(), "pinned_imports": 0});
    let req = verify_request(prepared, args);
    let module_started = Instant::now();
    let result = match pin {
        Some(p) => session.verify_with_imports(p, &req),
        None => session.verify_module(&req),
    };
    let mut checked = match result {
        Ok(module) => module,
        Err(report) => {
            row["report"] = serde_json::to_value(report)?;
            return Ok(row);
        }
    };
    row["pinned_imports"] = json!(checked.pinned_imports());
    let module_ms = module_started.elapsed().as_millis();
    let effective_started = Instant::now();
    let mut inspection = None;
    let effective = match sub.kind {
        Kind::Check | Kind::Refute => None,
        Kind::Reduce => {
            let inspection_input =
                json!({"statement": statement, "limits": parent.source().limits});
            let inspected = checked.theorem(&sub.theorem).inspect_with(
                "goldbach.premises/v1",
                &parent,
                &inspection_input,
            )?;
            let premises: Vec<String> = match &inspected.result {
                InspectionResult::Inspected { value } => serde_json::from_value(value.clone())?,
                InspectionResult::Rejected { code, reason } => {
                    row["report"] = json!({"outcome": "rejected", "module_outcome": checked.report().outcome,
                        "stage": "inspection", "code": code, "reason": reason, "inspection": inspected});
                    return Ok(row);
                }
            };
            ensure!(
                (2..=4).contains(&premises.len()),
                "invalid inspected premise count"
            );
            let effective = parent.source().implication_text(&premises);
            policy["children"] = json!(premises);
            inspection = Some(inspected);
            match checked.prepare_goal(&effective) {
                Ok(goal) => Some(goal),
                Err(error) => return Ok(incomplete("goal", "effective_goal_error", &error)),
            }
        }
    };
    let effective_ms = effective_started.elapsed().as_millis();
    let theorem_started = Instant::now();
    let mut target = checked.theorem(&sub.theorem);
    let theorem = match sub.kind {
        Kind::Refute => target.check_application_with_policy(&parent, "Not", &policy),
        Kind::Check | Kind::Reduce => {
            target.check_with_policy(effective.as_ref().unwrap_or(&parent), &policy)
        }
    };
    row["effective_goal"] = json!(theorem.goal);
    row["stages_ms"] = json!({"reference_goal": goal_ms, "module": module_ms,
        "effective_goal_and_inspection": effective_ms, "theorem_and_policy": theorem_started.elapsed().as_millis()});
    let mut report = serde_json::to_value(theorem)?;
    if let Some(data) = inspection {
        report["inspection"] = serde_json::to_value(data)?;
    }
    row["report"] = report;
    Ok(row)
}

fn run() -> Result<u8> {
    let args = Args::parse();
    let start = Instant::now();
    let manifest = args
        .warm_imports
        .as_ref()
        .or(args.authority.as_ref())
        .context("missing authority")?;
    let basis = PreparedModules::read(manifest)?;
    let mut config = SessionConfig::new(&args.toolchain_dir, &args.store);
    config.baseline = basis.baseline.clone();
    let mut session = Session::new(config)?;
    session.reuse_goal_environment(args.threads_per_module)?;
    let pin_started = Instant::now();
    let pin = if let (Some(directory), Some(id)) = (&args.readonly_imports, &args.snapshot_id) {
        Some(session.open_readonly_imports(directory, id)?)
    } else if args.warm_imports.is_some() {
        Some(
            session
                .pin_imports(&verify_request(basis, &args))
                .map_err(|_| anyhow::anyhow!("pinning imports failed"))?,
        )
    } else {
        None
    };
    let pin_ms = pin_started.elapsed().as_millis();
    let warm_started = Instant::now();
    let warmed = match &pin {
        Some(p) => session.warm_imports(p, args.threads_per_module.get())?,
        None => 0,
    };
    let mut output = std::io::stdout().lock();
    writeln!(
        output,
        "{}",
        json!({"issued_imports": pin.as_ref().map_or(0, |p| p.report().modules.len()),
        "warmed_prefix": warmed, "setup_ms": start.elapsed().as_millis(),
        "pin_ms": pin_ms, "warm_ms": warm_started.elapsed().as_millis()})
    )?;
    output.flush()?;
    let mut status = 0;
    for (index, line) in BufReader::new(File::open(&args.requests)?)
        .lines()
        .enumerate()
    {
        let sub: Submission = serde_json::from_str(&line?)?;
        ensure!(!sub.id.is_empty(), "missing request id");
        let id = sub.id.clone();
        let mut row = judge(&mut session, pin.as_ref(), &args, sub)
            .unwrap_or_else(|error| incomplete("request", "request_error", &error));
        row["line"] = json!(index + 1);
        row["id"] = json!(id);
        status = status.max(match row["report"]["outcome"].as_str() {
            Some("verified") => 0,
            Some("rejected") => 1,
            _ => 2,
        });
        writeln!(output, "{row}")?;
        output.flush()?;
    }
    Ok(status)
}

fn main() -> ExitCode {
    match run() {
        Ok(status) => ExitCode::from(status),
        Err(error) => {
            eprintln!("{error:#}");
            ExitCode::from(2)
        }
    }
}
