use anyhow::{Context, Result};
use clap::{Parser, Subcommand};
use evmdec::decompile::{Contract, Options, Refused};
use evmdec::fetch::{CodeCache, Policy, MAX_DEPTH};
use evmdec::rpc::Client;
use std::collections::BTreeMap;
use std::path::PathBuf;

#[derive(Parser)]
#[command(name = "evmdec", version, about = "EVM bytecode decompiler")]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(clap::Args)]
struct Asked {
    input: String,
    #[arg(
        long,
        help = "JSON-RPC endpoint(s), comma-separated (default: public endpoints of --chain, or $EVMDEC_RPC_URL)"
    )]
    rpc: Option<String>,
    #[arg(
        long,
        default_value = "mainnet",
        help = "Chain name or id for address lookups"
    )]
    chain: String,
    #[arg(
        long,
        help = "Do not resolve and decompile the implementation behind a proxy"
    )]
    no_follow_proxy: bool,
    #[arg(
        long,
        default_value_t = MAX_DEPTH,
        help = "Call edges to follow from the contract: 1 fetches what it calls, 2 also what those contracts call. At most 5; 0 fetches no dependency"
    )]
    depth: usize,
    #[arg(
        long,
        help = "Also decompile embedded contracts (CREATE/CREATE2 payloads)"
    )]
    embedded: bool,
    #[arg(
        long,
        help = "Name nothing by its signature: use no index and ask no service"
    )]
    no_sigs: bool,
    #[arg(
        long,
        help = "Print a file that always builds: a function whose text a compiler would refuse is kept as its code"
    )]
    exact: bool,
}

enum Shown {
    File,
    Checked,
    Facts,
}

#[derive(Subcommand)]
enum Cmd {
    #[command(about = "Show bytecode facts: kind, size, compiler metadata")]
    Info { file: PathBuf },
    #[command(about = "Linear disassembly")]
    Disasm { file: PathBuf },
    #[command(about = "Control-flow recovery statistics")]
    Cfg { file: PathBuf },
    #[command(
        about = "Decompile to a Solidity file. INPUT is a file (binary or hex), a hex string, or a 0x address"
    )]
    Decompile(Asked),
    #[command(
        hide = true,
        about = "For this project's tests: the Solidity file built with a compiler and compared with the bytecode"
    )]
    Checked(Asked),
    #[command(
        hide = true,
        about = "For this project's tests: what was recovered from a contract, as JSON"
    )]
    Facts(Asked),
    #[command(
        hide = true,
        about = "For this project's tests: what a compiler would refuse in a Solidity file, found without one, as JSON"
    )]
    Refused {
        #[arg(help = "A Solidity file")]
        source: PathBuf,
    },
    #[command(
        about = "Block-level oracle: execute every basic block concretely and through the lifted IR"
    )]
    Verify {
        file: PathBuf,
        #[arg(long, default_value_t = 8, help = "Random states per block")]
        runs: usize,
        #[arg(long, default_value_t = 1)]
        seed: u64,
        #[arg(long)]
        verbose: bool,
        #[arg(long)]
        json: bool,
    },
    #[command(
        about = "Run the original bytecode and a Solidity source on the same calls and compare what they do. With no source, say how far the calls reach into the original"
    )]
    Check {
        #[arg(help = "The original bytecode, binary or hex")]
        original: PathBuf,
        #[arg(help = "A Solidity file to compile and compare with it")]
        source: Option<PathBuf>,
        #[arg(long, default_value_t = 64, help = "Calls drawn per function")]
        runs: usize,
        #[arg(
            long,
            help = "For a source in a newer Solidity than the original: compare on well-formed calls only, and take any two built-in failures as the same"
        )]
        loose: bool,
        #[arg(long)]
        json: bool,
    },
    #[command(
        about = "Look up selectors (8 hex digits) or event topics (64 hex digits) in the signature dictionary and the local index; with no argument, report which index is in use"
    )]
    Sigs {
        #[arg(help = "4-byte selectors or 32-byte topic hashes, with or without 0x")]
        hashes: Vec<String>,
    },
}

fn load(file: &PathBuf) -> Result<Vec<u8>> {
    let code = read(file)?;
    // Every command reads Tron's code with Tron's instructions, not only the decompiler.
    evmdec::opcode::read_as(evmdec::opcode::Dialect::Detected, &code);
    Ok(code)
}

fn read(file: &PathBuf) -> Result<Vec<u8>> {
    let raw = std::fs::read(file).with_context(|| format!("reading {}", file.display()))?;
    // Hex is often folded into lines. Read as raw bytes, the line ends and digits would
    // decompile as code that is not there.
    let text: Option<String> = raw.is_ascii().then(|| {
        let text = String::from_utf8_lossy(&raw);
        text.split_ascii_whitespace().collect()
    });
    let hex = text.filter(|t| t.starts_with("0x") || t.chars().all(|c| c.is_ascii_hexdigit()));
    let code = match hex {
        Some(hex) => evmdec::hex::decode(&hex).map_err(|e| anyhow::anyhow!(e))?,
        None => raw,
    };
    if code.is_empty() {
        anyhow::bail!("{} holds no code", file.display());
    }
    Ok(code)
}

// Whether names were learned online that this result was printed without. Only a
// program with no index installed learns any.
fn learned(c: &Contract) -> bool {
    let (selectors, topics) = c.unnamed();
    if evmdec::sigdb::global().is_some() || (selectors.is_empty() && topics.is_empty()) {
        return false;
    }
    let found = evmdec::sigs::learn(&selectors, &topics);
    let asked = selectors.len() + topics.len();
    eprintln!("no signature index is installed: found {found} of {asked} names online");
    found > 0
}

// Output piped into a command that stops reading, such as head, is not a failure.
fn quiet_on_closed_pipe() {
    let default = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let text = info.payload().downcast_ref::<String>();
        if text.is_some_and(|t| t.starts_with("failed printing to stdout")) {
            std::process::exit(0);
        }
        default(info);
    }));
}

fn load_input(input: &str) -> Result<Vec<u8>> {
    let p = PathBuf::from(input);
    if p.exists() {
        return load(&p);
    }
    let t = input.trim();
    if t.starts_with("0x") || (t.len() > 8 && t.chars().all(|c| c.is_ascii_hexdigit())) {
        let code = evmdec::hex::decode(t).map_err(|e| anyhow::anyhow!(e))?;
        if code.is_empty() {
            anyhow::bail!("'{input}' holds no code");
        }
        return Ok(code);
    }
    anyhow::bail!("'{}' is neither a file, a hex string nor an address", input)
}

fn fetch_and_decompile(
    address: &str,
    rpc: Option<&str>,
    chain: &str,
    policy: Policy,
    opts: &mut Options,
) -> Result<Contract> {
    let client = Client::new(rpc, chain).map_err(|e| anyhow::anyhow!(e))?;
    let mut cache = CodeCache::new();
    let mut fetch = |opts: &Options| {
        let mut log = |line: &str| eprintln!("{line}");
        evmdec::fetch::fetch(&client, address, chain, opts, policy, &mut cache, &mut log)
            .map_err(|e| anyhow::anyhow!(e))
    };
    let c = fetch(opts)?;
    // The names can only be asked for once the code is here. The second pass reads the
    // code from the cache and uses them.
    match !opts.no_sigs && learned(&c) {
        true => fetch(opts),
        false => Ok(c),
    }
}

fn print_check(report: &evmdec::check::Report) {
    for f in &report.functions {
        let verdict = match (&f.differs, f.unproven) {
            (Some(why), _) => format!("DIFFERS: {why}"),
            (None, Some(why)) => format!("unproven, {why}"),
            (None, None) => "equal".to_string(),
        };
        let unsettled = match f.unsettled {
            0 => String::new(),
            n => format!(", {n} unsettled"),
        };
        println!(
            "{:<44} {:>3} runs, {:>3} returned{unsettled}: {verdict}",
            f.signature, f.runs, f.returned
        );
    }
    println!("{}", tally(report));
}

// A result that no call showed is said beside the count it is part of, wherever the
// count is printed.
fn tally(report: &evmdec::check::Report) -> String {
    let equal = report.functions.iter().filter(|f| f.differs.is_none());
    let unproven = match report.unproven_count() {
        0 => String::new(),
        n => format!(" ({n} of them unproven)"),
    };
    format!(
        "{} of {} equal{unproven}, branch outcomes reached in the original: {} of {}",
        equal.count(),
        report.functions.len(),
        report.branches_reached,
        report.branches
    )
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    quiet_on_closed_pipe();
    match evmdec::clock::on_worker(|| run(cli)) {
        Ok(done) => done,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

fn decompiled(asked: Asked, shown: &Shown) -> Result<()> {
    let Asked {
        input,
        rpc,
        chain,
        no_follow_proxy,
        depth,
        embedded,
        no_sigs,
        exact,
    } = asked;
    // The forms the tests ask for are built on the file that always builds.
    let refused = match exact || !matches!(shown, Shown::File) {
        true => Refused::KeptAsCode,
        false => Refused::LeftAsText,
    };
    let mut opts = Options {
        embedded,
        no_sigs,
        refused,
        ..Options::default()
    };
    // An address written Tron's way is taken as the hex a node wants, on Tron.
    let on_chain = evmdec::rpc::asked_for(&input, &chain);
    let is_addr = on_chain.is_some();
    let (input, chain) = on_chain.unwrap_or((input, chain));
    let code = if is_addr {
        None
    } else {
        Some(load_input(&input)?)
    };
    if let (false, Some(code)) = (no_sigs, &code) {
        learned(&evmdec::decompile::decompile(code, &opts));
    }
    let c = match code {
        None => fetch_and_decompile(
            &input,
            rpc.as_deref(),
            &chain,
            Policy {
                follow: !no_follow_proxy,
                depth: depth.min(MAX_DEPTH),
                ..Policy::default()
            },
            &mut opts,
        )?,
        Some(code) => {
            let opts2 = opts.clone();
            match std::panic::catch_unwind(move || evmdec::decompile::decompile(&code, &opts2)) {
                Ok(c) => c,
                Err(_) => {
                    eprintln!("internal error while decompiling; printing the disassembly instead (please report this bytecode)");
                    let code = load_input(&input)?;
                    let info = evmdec::metadata::analyze(&code);
                    for i in evmdec::disasm::disassemble(&info.runtime) {
                        println!("{}", evmdec::disasm::format_instruction(&i));
                    }
                    anyhow::bail!("the decompiler failed on this input");
                }
            }
        }
    };
    if matches!(shown, Shown::Checked) {
        let out = evmdec::solidity::raised_file(&c, 16).map_err(|e| anyhow::anyhow!(e))?;
        print!("{}", out.source);
        for why in &out.refused {
            let first = why.lines().take(3).collect::<Vec<_>>().join(" ");
            eprintln!("a fuller form was refused: {first}");
        }
        // A function no signature is known for is written under the name its selector
        // gives it. It is checked like the others and counted apart from them.
        let unnamed = out.plain.iter().filter(|n| n.starts_with("func_")).count();
        eprintln!(
            "built with solc {}, {} functions by name, {} as plain Solidity, and {} more under their selector{}{}",
            out.compiler,
            out.headers - unnamed,
            out.plain.len() - unnamed,
            unnamed,
            if out.plain.is_empty() { "" } else { ": " },
            out.plain.join(", ")
        );
        if !out.kept.is_empty() {
            eprintln!(
                "{} helpers they call are kept as their code: {}",
                out.kept.len(),
                out.kept.join(", ")
            );
        }
        eprintln!("{}", tally(&out.report));
        for f in out.report.functions.iter().filter(|f| f.differs.is_some()) {
            let why = f.differs.as_deref().unwrap_or("");
            eprintln!("{} DIFFERS: {why}", f.signature);
        }
        if !out.report.equal() {
            std::process::exit(1);
        }
    } else if matches!(shown, Shown::Facts) {
        println!("{}", serde_json::to_string_pretty(&c)?);
    } else {
        print!("{}", c.source);
    }
    Ok(())
}

fn run(cli: Cli) -> Result<()> {
    match cli.cmd {
        Cmd::Info { file } => {
            let code = load(&file)?;
            let info = evmdec::metadata::analyze(&code);
            println!("{}", serde_json::to_string_pretty(&info)?);
        }
        Cmd::Cfg { file } => {
            let code = load(&file)?;
            let info = evmdec::metadata::analyze(&code);
            let t = std::time::Instant::now();
            let prog = evmdec::cfg::Program::new(info.runtime.clone());
            let code_end = info
                .metadata
                .as_ref()
                .map(|m| m.offset)
                .unwrap_or(prog.code.len());
            let rec = evmdec::cfg::recover(&prog, code_end);
            let total_nodes: usize = rec.main.nodes.len()
                + rec.functions.values().map(|u| u.nodes.len()).sum::<usize>()
                + rec.orphans.values().map(|u| u.nodes.len()).sum::<usize>();
            let code_blocks = prog.blocks.iter().filter(|b| b.start < code_end).count();
            println!("blocks={} code_blocks={} main_nodes={} functions={} orphans={} total_nodes={} unresolved_jumps={} budget_exhausted={} time={:?}",
                prog.blocks.len(), code_blocks, rec.main.nodes.len(), rec.functions.len(), rec.orphans.len(), total_nodes, rec.unresolved_jumps.len(), rec.budget_exhausted, t.elapsed());
            for pc in &rec.unresolved_jumps {
                println!("  unresolved jump ending at {:#x}", pc);
            }
            if let Ok(v) = std::env::var("EVMDEC_SUMMARY") {
                let an = evmdec::cfg::Analysis::new(&prog);
                for pcs in v.split(',') {
                    let pc = usize::from_str_radix(pcs.trim_start_matches("0x"), 16)?;
                    let b = prog.block_at_pc[&pc];
                    let s = an.summary(b);
                    println!(
                        "  summary {:#x}: exits={:?} may_halt={} unresolved={} blocks={}",
                        pc,
                        s.exits,
                        s.may_halt,
                        s.unresolved,
                        s.blocks.len()
                    );
                }
            }
            if std::env::var("EVMDEC_CTX").is_ok() {
                let mut per: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
                for n in &rec.main.nodes {
                    per.entry(n.block).or_default().push(n.id);
                }
                let mut v: Vec<(usize, usize)> = per.iter().map(|(b, v)| (v.len(), *b)).collect();
                v.sort_unstable_by(|a, b| b.cmp(a));
                for (cnt, b) in v.iter().take(5) {
                    println!("  main block {:#x} nodes={}", prog.blocks[*b].start, cnt);
                    for id in per[b].iter().take(5) {
                        let n = &rec.main.nodes[*id];
                        println!(
                            "     {:?} preds={:?}",
                            n.entry,
                            n.preds
                                .iter()
                                .map(|p| format!(
                                    "{:#x}",
                                    prog.blocks[rec.main.nodes[*p].block].start
                                ))
                                .collect::<Vec<_>>()
                        );
                    }
                }
            }
        }
        Cmd::Decompile(asked) => decompiled(asked, &Shown::File)?,
        Cmd::Checked(asked) => decompiled(asked, &Shown::Checked)?,
        Cmd::Facts(asked) => decompiled(asked, &Shown::Facts)?,
        Cmd::Refused { source } => {
            let text = std::fs::read_to_string(&source)
                .with_context(|| format!("reading {}", source.display()))?;
            let found: Vec<serde_json::Value> = evmdec::sema::faults(&text)
                .iter()
                .map(|fault| {
                    serde_json::json!({
                        "from": fault.span.from,
                        "to": fault.span.to,
                        "message": fault.message,
                        "relaxed": fault.needs.is_some(),
                    })
                })
                .collect();
            println!("{}", serde_json::to_string_pretty(&found)?);
        }
        Cmd::Verify {
            file,
            runs,
            seed,
            verbose,
            json,
        } => {
            let code = load(&file)?;
            let info = evmdec::metadata::analyze(&code);
            let st = evmdec::verify::verify(
                &info.runtime,
                &evmdec::verify::VerifyOptions {
                    runs,
                    seed,
                    verbose,
                },
            );
            let c = evmdec::decompile::decompile(&code, &Options::default());
            let walked = evmdec::walk::walk(&c, runs);
            if json {
                let mut all = serde_json::to_value(&st)?;
                all["walk"] = serde_json::to_value(&walked)?;
                println!("{}", serde_json::to_string_pretty(&all)?);
            } else {
                println!(
                    "graph walked beside {} runs: {} steps, {} calls and {} values, {} runs left unsure, {} off the graph",
                    walked.runs,
                    walked.steps,
                    walked.calls,
                    walked.values,
                    walked.unsure,
                    walked.off.len()
                );
                for said in walked.off.iter().take(20) {
                    println!("  {said}");
                }
                println!(
                    "blocks={} runs={} agree={} mismatch={} inconclusive={}",
                    st.blocks, st.runs, st.agree, st.mismatch, st.inconclusive
                );
                println!("blocks verified={} mismatched={} inconclusive={}; instructions verified {}/{} ({:.3}%)", st.blocks_verified, st.blocks_mismatched, st.blocks_inconclusive, st.instructions_verified, st.instructions_total, 100.0 * st.instructions_verified as f64 / st.instructions_total.max(1) as f64);
                let mut reasons: Vec<(&String, &usize)> = st.inconclusive_reasons.iter().collect();
                reasons.sort_by(|a, b| b.1.cmp(a.1));
                for (r, n) in reasons.iter().take(8) {
                    println!("  inconclusive: {} x{}", r, n);
                }
                for m in st.mismatches.iter().take(20) {
                    println!("  {}", m);
                }
            }
        }
        Cmd::Sigs { hashes } => {
            if hashes.is_empty() {
                match evmdec::sigdb::global() {
                    Some(db) => println!("local index: {} signatures", db.len()),
                    None => println!(
                        "local index: none, names are asked for online (set EVMDEC_SIGS or install sigs.idx; see corpus/build_sigs.py)"
                    ),
                }
            }
            for h in &hashes {
                let hex = h.trim().trim_start_matches("0x");
                let line = match hex.len() {
                    8 => {
                        let sel = u32::from_str_radix(hex, 16)
                            .with_context(|| format!("bad selector {h}"))?;
                        let mut names: Vec<String> = Vec::new();
                        if let Some(s) = evmdec::sigs::function(sel) {
                            names.push(s.into_owned());
                        }
                        if let Some(s) = evmdec::sigs::error(sel) {
                            if !names.iter().any(|n| n == &*s) {
                                names.push(s.into_owned());
                            }
                        }
                        if let Some(db) = evmdec::sigdb::global() {
                            for s in db.selector(sel) {
                                if !names.contains(&s) {
                                    names.push(s);
                                }
                            }
                        }
                        names.join(" | ")
                    }
                    64 => {
                        let bytes = evmdec::hex::decode(hex).map_err(|e| anyhow::anyhow!(e))?;
                        let topic: [u8; 32] = bytes[..]
                            .try_into()
                            .expect("64 hex digits decode to 32 bytes");
                        evmdec::sigs::event(&topic)
                            .map(|s| s.into_owned())
                            .unwrap_or_default()
                    }
                    _ => anyhow::bail!("'{h}' is neither a 4-byte selector nor a 32-byte topic"),
                };
                println!("0x{hex} {}", if line.is_empty() { "?" } else { &line });
            }
        }
        Cmd::Check {
            original,
            source,
            runs,
            loose,
            json,
        } => {
            let code = load(&original)?;
            let report = match source {
                Some(path) => {
                    let text = std::fs::read_to_string(&path)
                        .with_context(|| format!("reading {}", path.display()))?;
                    let (built, report) = evmdec::check::against_source(&code, &text, runs, loose)
                        .map_err(|e| anyhow::anyhow!(e))?;
                    eprintln!("contract {} built with solc {}", built.name, built.compiler);
                    report
                }
                None => {
                    let c = evmdec::decompile::decompile(&code, &Options::default());
                    let entries = evmdec::check::entries(&c, &[]);
                    evmdec::check::compare(&c.info.runtime, &c.info.runtime, &entries, runs)
                }
            };
            if json {
                println!("{}", serde_json::to_string_pretty(&report)?);
            } else {
                print_check(&report);
            }
            if !report.equal() {
                eprintln!("the source does not do what the original does");
                std::process::exit(1);
            }
        }
        Cmd::Disasm { file } => {
            let code = load(&file)?;
            let info = evmdec::metadata::analyze(&code);
            for i in evmdec::disasm::disassemble(&info.runtime) {
                println!("{}", evmdec::disasm::format_instruction(&i));
            }
        }
    }
    Ok(())
}
