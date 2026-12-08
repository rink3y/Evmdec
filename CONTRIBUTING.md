# Contributing

## Before you push

```sh
cargo fmt --all
cargo clippy --workspace --all-targets --all-features
cargo test --workspace
python3 corpus/bench.py
RUNS=8 ./corpus/verify_all.sh
DIR=testdata/tron RUNS=8 ./corpus/verify_all.sh
./corpus/exact_all.sh
```

Clippy is kept at zero warnings. `bench.py` measures interface recovery on the audited corpus.
`verify_all.sh` runs the block oracle, where every block must agree with the interpreter, and
walks the graph beside whole runs, where no step, call, value or statement may be off. It is
run once more on `testdata/tron`, contracts whose code has the instructions only Tron has.
The numbers those print are the ones in the README. A change that moves them has to say so.

A report from the walk names a function and a place in the code. It is either a wrong read
by the decompiler or a wrong assumption in the walk, and it is not silenced before it is
known which.

The program carries no list of signatures. A test run and the three scripts name things by
`testdata/signatures.txt`, which `.cargo/config.toml` and the scripts point `EVMDEC_SIGS`
at, so the numbers are the same on every machine and nothing is asked online. A test that
needs a new name adds its signature to that file.

A wider sample than `testdata` is fetched with `python3 corpus/harvest.py --out sample --ids
corpus/sample_ids_multichain.txt` (or `sample_ids.txt` for mainnet only).
`./corpus/run_sample.sh` prints one line for each contract in it, and the other scripts read it
with `DIR=sample ./corpus/verify_all.sh` and `python3 corpus/bench.py --dir sample`.

`testdata/logic` holds contracts written to be decompiled, one feature to a function, each built
with solc 0.4.26 to 0.8.39. `python3 corpus/logic.py run` decompiles every build, with and
without names, and runs the printed file beside the bytecode. `report` then says for each
function whether its text was equal, whether it was kept as code and equal, different, or
refused by the compiler, and `report --why` groups the reasons. `agree` asks solc and the
program what each would refuse in the text every function is first given, and `report --of
agree` shows where they part. `own` asks the same as `run` of the checked file. `build`
compiles the sources again and fetches the compilers it needs.

`python3 corpus/logic.py ratchet` holds the counts of the last `run` and `agree` against the
ones kept in `testdata/logic/baseline.json`, and fails where a contract has more functions
that differ, are refused or are unproven, or fewer that are equal. A contract or a step the
kept file holds and the run lacks fails it too, and a contract the kept file does not hold
yet is held to nothing differing. CI runs `run`, `agree` and `ratchet` on every change. A
change that makes the counts better keeps them with `ratchet --write`, and the new file is
part of the change. The one Vyper fixture is built with
`pip install vyper==0.4.0`, which only `build` needs: its code and names are kept beside it.

`python3 corpus/gen.py` writes contracts at random, one for each seed, and puts each
through the same comparison. It finds what the written fixtures did not think of: a seed
always gives the same contract, so a fault it finds is found again. `--seeds` and `--start`
choose the seeds. The seeds that have found a fault are listed in the script, each with a
hash of the contract it wrote then, so a change to the generator that writes another
contract for a kept seed fails. `--found` runs those alone, and CI runs them on every
change. A seed that finds a new fault is added to the list with the fix.

`testdata/logic/min` holds one small contract for each fault that was found there. The
tests in `crates/cli/tests/logic.rs` decompile each twice, with the names in
`testdata/logic/min/signatures.txt` and with none, and run the whole printed file beside
its code, so a fault that comes back fails a test. A function kept as its code is that code
run beside itself, which shows nothing of the text, so each test also says how many
functions of the named file may be kept that way. A new fault gets a contract there first,
built with `python3 corpus/logic.py min`, and a test that fails until it is fixed.

`evmdec decompile` prints text to be read and asks no compiler. `evmdec decompile --exact`
prints the file that always builds, and asks none either: what a compiler would refuse is
found by the program itself, in `syntax.rs`, `sema.rs` and `depth.rs`, and a function found
that way is printed as its exact code. The tests and the tools in `corpus/` use that form,
since only a file that builds can be run beside the bytecode. The rules there are solc's, and where the two could
part they are measured: `python3 corpus/stack.py` finds how many locals solc reaches under
each kind of statement and fails if the program lets through one more.

## Style

Google's Rust style guide, `rustfmt.toml` as committed. Named-field structs over tuples of more
than two elements. An `allow` attribute states its `reason` inside the attribute.

## Comments

As few as possible. Names and structure say what the code does, so a comment never does.

- A comment may only say why: the reason behind a choice, a warning about something that could
  break, or a workaround or a line that looks wrong and is there on purpose.
- If a comment would not stop a future mistake, it is deleted.
- No documentation comments on functions, types or files. Text a program shows its user, such
  as command-line help, goes in an attribute or a string, not in a doc comment.
- Short plain sentences, the way a developer jots them down. No semicolons: two sentences.
- Config files carry no comments between settings. Each section gets one block above it: a
  dashed line, the section name and what it is for, one aligned line per setting, a dashed line.

## Commits

One change per commit. The message says what moved and why, not how. No sign-offs, no
trailers, no tool attributions.
