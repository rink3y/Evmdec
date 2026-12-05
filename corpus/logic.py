#!/usr/bin/env python3
import argparse, hashlib, json, os, re, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(ROOT, "testdata", "logic")
OUT = os.path.join(ROOT, "target", "logic")
BIN = os.environ.get("BIN", os.path.join(ROOT, "target", "release", "evmdec"))
CACHE = os.environ.get("EVMDEC_SOLC_DIR", os.path.expanduser("~/.cache/evmdec/solc"))
RELEASES = "https://binaries.soliditylang.org/linux-amd64"
SIGS = os.path.join(DIR, "signatures.txt")

# One compiler for each change in how arithmetic, the decoder or the opcodes are written.
COMPILERS = ["0.4.26", "0.5.17", "0.6.12", "0.7.6", "0.8.4", "0.8.15", "0.8.19", "0.8.26", "0.8.39"]
PLAIN = {"0.7.6", "0.8.26"}
IR = {"0.8.26", "0.8.39"}

def ver(text): return tuple(int(x) for x in text.split("."))

def releases():
    listed = os.path.join(CACHE, "list-linux-amd64.json")
    if not os.path.exists(listed):
        os.makedirs(CACHE, exist_ok=True)
        subprocess.run(["curl", "-sSf", "-o", listed, f"{RELEASES}/list.json"], check=True)
    return json.load(open(listed))["releases"]

# What the list says each file hashes to. A compiler is run, so it has to be the one listed.
def listed_hash(name):
    builds = json.load(open(os.path.join(CACHE, "list-linux-amd64.json")))["builds"]
    return next(b["sha256"] for b in builds if b["path"] == name).removeprefix("0x")

# A step that hangs would hold a whole run. One that runs out of time counts as failed.
def ran(cmd, env=None, limit=900):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=limit)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(cmd, 124, "", f"no answer in {limit} seconds")

# Several threads can want one compiler at once, so each fetches under a name of its own
# and moves the file into place whole.
def solc(version):
    name = releases()[version]
    path = os.path.join(CACHE, name)
    if not os.path.exists(path):
        part = f"{path}.{os.getpid()}.{threading.get_ident()}.part"
        subprocess.run(["curl", "-sSf", "-o", part, f"{RELEASES}/{name}"], check=True)
        if hashlib.sha256(open(part, "rb").read()).hexdigest() != listed_hash(name):
            sys.exit(f"{name} is not the file the list of releases names")
        os.chmod(part, 0o755)
        os.rename(part, path)
    return path

def pragma(source):
    found = re.search(r"^pragma solidity ([^;]+);", source, re.M)
    return found.group(1).strip() if found else ""

def fits(version, asked):
    v = ver(version)
    for op, want in re.findall(r"(\^|>=|<=|>|<|=|~)?\s*(\d+\.\d+\.\d+)", asked):
        w = ver(want)
        top = (w[0], w[1] + 1, 0) if w[0] == 0 else (w[0] + 1, 0, 0)
        ok = {"^": w <= v < top, "~": w <= v < (w[0], w[1] + 1, 0), ">=": v >= w, "<=": v <= w,
              ">": v > w, "<": v < w, "=": v == w, "": v == w}[op]
        if not ok: return False
    return True

# The newest compiler a pragma lets in, up to the last one the fixtures are built with:
# a release made tomorrow must not change what is tested today.
def newest(asked):
    known = (v for v in releases() if ver(v) <= ver(COMPILERS[-1]))
    return max((v for v in known if fits(v, asked)), key=ver)

def sources():
    return sorted(os.path.splitext(f)[0] for f in os.listdir(DIR) if f.endswith((".sol", ".vy")))

def in_vyper(name):
    return os.path.exists(os.path.join(DIR, name + ".vy"))

# A Vyper fixture is built by the one compiler its pragma names. What that compiler said
# of it is kept beside the code, so that a run needs no Vyper.
def vyper_version(name):
    return re.search(r"^# pragma version (\S+)", open(os.path.join(DIR, name + ".vy")).read(), re.M).group(1)

def vyper_built(name):
    path = os.path.join(DIR, name + ".vy")
    run = subprocess.run(["vyper", "-f", "combined_json", path], capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"{name} with vyper:\n{run.stderr}\nVyper is installed with: pip install vyper=={vyper_version(name)}")
    made = json.loads(run.stdout)
    made = next(v for k, v in made.items() if k != "version")
    hashes = {sig: sel[2:].rjust(8, "0") for sig, sel in made["method_identifiers"].items()}
    return {"bin-runtime": made["bytecode_runtime"][2:], "hashes": hashes, "abi": made["abi"]}

def builds(name):
    if in_vyper(name):
        yield "vyper" + vyper_version(name), ""
        return
    asked = pragma(open(os.path.join(DIR, name + ".sol")).read())
    for v in COMPILERS:
        if not fits(v, asked): continue
        yield v, ""
        if v in PLAIN: yield v, "noopt"
        if v in IR: yield v, "ir"

def compiled(name, version, kind):
    if in_vyper(name):
        return json.load(open(os.path.join(DIR, f"{name}.{version}.json")))
    flags = [] if kind == "noopt" else ["--optimize", "--optimize-runs", "200"]
    flags += ["--via-ir"] if kind == "ir" else []
    path = os.path.join(DIR, name + ".sol")
    run = subprocess.run([solc(version), "--combined-json", "bin-runtime,hashes,abi", *flags, path],
                         capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"{name} with solc {version} {kind}:\n{run.stderr}")
    made = json.loads(run.stdout)["contracts"]
    return next(c for key, c in made.items() if key.endswith(":" + name))

def abi_names(abi, kind):
    abi = json.loads(abi) if isinstance(abi, str) else abi
    return [f"{e['name']}({','.join(i['type'] for i in e['inputs'])})" for e in abi if e["type"] == kind]

MIN = os.path.join(DIR, "min")

# One small contract for one fault, built once with the compiler its pragma names. A test
# decompiles it and runs the whole printed file beside the code.
def build_min():
    names = set()
    for f in sorted(f for f in os.listdir(MIN) if f.endswith(".sol")):
        name, path = f[:-4], os.path.join(MIN, f)
        text = open(path).read()
        flags = [] if "// build: no optimizer" in text else ["--optimize", "--optimize-runs", "200"]
        flags += ["--via-ir"] if "// build: through IR" in text else []
        version = newest(pragma(text))
        run = subprocess.run([solc(version), "--combined-json", "bin-runtime,hashes,abi", *flags, path],
                             capture_output=True, text=True)
        if run.returncode != 0:
            sys.exit(f"{name} with solc {version}:\n{run.stderr}")
        made = json.loads(run.stdout)["contracts"]
        built = next(c for key, c in made.items() if key.endswith(":" + name))
        code = built["bin-runtime"]
        open(os.path.join(MIN, name + ".hex"), "w").write(code + "\n")
        names.update(built["hashes"])
        names.update(n for kind in ("event", "error") for n in abi_names(built["abi"], kind))
        print(f"min/{name:30} {len(code) // 2:6} bytes")
    # The tests read these files with the names their functions have, so that a function
    # is text where it can be, and not kept as code for want of a name.
    with open(os.path.join(MIN, "signatures.txt"), "w") as f:
        f.write("# The signatures of the contracts in this directory. corpus/logic.py writes this file.\n")
        f.write("".join(s + "\n" for s in sorted(names)))

def build():
    functions, events, errors = set(), set(), set()
    for name in sources():
        for version, kind in builds(name):
            tag = ".".join(x for x in [name, version, kind] if x)
            if in_vyper(name):
                json.dump(vyper_built(name), open(os.path.join(DIR, tag + ".json"), "w"), indent=1, sort_keys=True)
            c = compiled(name, version, kind)
            open(os.path.join(DIR, tag + ".hex"), "w").write(c["bin-runtime"] + "\n")
            functions.update(c["hashes"])
            events.update(abi_names(c["abi"], "event"))
            errors.update(abi_names(c["abi"], "error"))
            print(f"{tag:34} {len(c['bin-runtime']) // 2:6} bytes")
    with open(SIGS, "w") as f:
        f.write("# The signatures of the contracts in this directory. corpus/logic.py writes this file.\n")
        for title, names in [("functions", functions), ("events", events), ("errors", errors)]:
            f.write(f"\n# {title}\n" + "".join(s + "\n" for s in sorted(names)))

HASHES = {}
def selectors(name):
    if name not in HASHES:
        version = next(v for v, _ in builds(name))
        HASHES[name] = {sel: sig for sig, sel in compiled(name, version, "")["hashes"].items()}
    return HASHES[name]

HEAD = re.compile(r"^    (function (\w+)|constructor|fallback|receive|modifier (\w+))\b.*\{$")

def functions_of(lines):
    found, i = [], 0
    while i < len(lines):
        head = HEAD.match(lines[i])
        if head:
            end = next(j for j in range(i + 1, len(lines)) if lines[j] == "    }")
            found.append({"name": head.group(2) or head.group(3) or head.group(1), "from": i, "to": end})
            i = end
        i += 1
    return found

# The code a file keeps as it was is one long block, which the optimizer works on for
# minutes and then gives up on. Such a file is built without it.
def errors_of(text, version):
    ask = {"language": "Solidity", "sources": {"contract.sol": {"content": text}},
           "settings": {"optimizer": {"enabled": "function _original() private" not in text, "runs": 200},
                        "outputSelection": {"*": {"*": ["evm.deployedBytecode.object"]}}}}
    run = subprocess.run([solc(version), "--standard-json"], input=json.dumps(ask), capture_output=True, text=True)
    said = json.loads(run.stdout).get("errors", [])
    return [e for e in said if e["severity"] == "error"]

def line_of(text, offset):
    return text.encode()[:offset].count(b"\n")

# A function the compiler refuses is emptied, so the rest of the file can still be run
# beside the bytecode. What called it is then no test of anything either. A parameter with
# no data location is given one, so that one known fault does not hide the body under it.
def stubbed(text, version):
    refused, whole, mended, gone = {}, [], [], {}
    for _ in range(60):
        errors = errors_of(text, version)
        if not errors:
            return text, refused, whole, mended
        lines = text.split("\n")
        spans = functions_of(lines)
        place = lambda e: e.get("sourceLocation", {}).get("start", -1)
        located = [e for e in errors if "Data location must be" in e["message"] and place(e) >= 0]
        if located:
            raw = text.encode()
            for e in sorted(located, key=place, reverse=True):
                start, end = e["sourceLocation"]["start"], e["sourceLocation"]["end"]
                kind, _, name = raw[start:end].decode().rpartition(" ")
                raw = raw[:start] + f"{kind} calldata {name}".encode() + raw[end:]
                inside = next((f for f in spans if f["from"] <= line_of(text, start) <= f["to"]), None)
                mended.append(inside["name"] if inside else "?")
            text = raw.decode()
            continue
        moved = False
        for e in errors:
            line = line_of(text, place(e)) if place(e) >= 0 else -1
            inside = next((f for f in spans if f["from"] <= line <= f["to"]), None)
            if inside is None:
                if e["message"] not in whole: whole.append(e["message"])
                continue
            about = text.encode()[place(e):e["sourceLocation"]["end"]].decode(errors="replace")
            said = f"{e['message']} [{' '.join(about.split())[:70]}]"
            if about in gone: said = f"calls {about}, refused for: {gone[about]}"
            reasons = refused.setdefault(inside["name"], [])
            if said not in reasons: reasons.append(said)
            if lines[inside["from"]] is None: continue
            emptied = lines[inside["from"] + 1] == "        revert();"
            if line == inside["from"] or emptied:
                gone[inside["name"]] = reasons[0]
                for k in range(inside["from"], inside["to"] + 1): lines[k] = None
            else:
                for k in range(inside["from"] + 1, inside["to"]): lines[k] = None
                lines[inside["from"] + 1] = "        revert();"
            moved = True
        if not moved:
            return None, refused, whole, mended
        text = "\n".join(l for l in lines if l is not None)
    return None, refused, whole, mended

# The functions the program left as their code, each with why: the first line of the
# comment it wrote above the text the function would have had.
NOTE = "    // Kept as the code it was. "
def kept_as_code(text):
    lines, found = text.split("\n"), {}
    for i, line in enumerate(lines):
        if not line.startswith(NOTE): continue
        head = next((l for l in lines[i + 1:i + 6] if re.match(r"    //     (function \w+|fallback|receive)", l)), "")
        named = re.match(r"    //     (?:function (\w+)|(fallback|receive))", head)
        if named: found[named.group(1) or named.group(2)] = line[len(NOTE):]
    return found

def reach(text, refused):
    lines = text.split("\n")
    bodies = {f["name"]: "\n".join(lines[f["from"] + 1:f["to"]]) for f in functions_of(lines)}
    through = {}
    grew = True
    while grew:
        grew = False
        for name, body in bodies.items():
            if name in refused or name in through: continue
            via = [h for h in list(refused) + list(through) if re.search(rf"\b{re.escape(h)}\(", body)]
            if via:
                through[name] = via
                grew = True
    return through

def header_types(head):
    def listed(part):
        depth, items, now = 0, [], ""
        for ch in part:
            depth += ch in "([" ; depth -= ch in ")]"
            if ch == "," and depth == 0:
                items.append(now); now = ""
            else:
                now += ch
        items.append(now)
        kinds = []
        for item in (i.strip() for i in items if i.strip()):
            words = [w for w in item.split(" ") if w not in ("calldata", "memory", "storage", "payable")]
            kinds.append(words[0])
        return ",".join(kinds)
    def inside(text, at):
        depth = 0
        for k in range(at, len(text)):
            depth += text[k] == "("; depth -= text[k] == ")"
            if depth == 0: return text[at + 1:k]
        return ""
    params = inside(head, head.index("("))
    back = head.find("returns (")
    return listed(params), listed(inside(head, back + 8)) if back >= 0 else ""

def abi_type(entry):
    if not entry["type"].startswith("tuple"): return entry["type"]
    return "(" + ",".join(abi_type(c) for c in entry["components"]) + ")" + entry["type"][5:]

ABIS = {}
def abis(name):
    if name not in ABIS:
        version = next(v for v, _ in builds(name))
        abi = compiled(name, version, "")["abi"]
        abi = json.loads(abi) if isinstance(abi, str) else abi
        ABIS[name] = {f"{e['name']}({','.join(abi_type(i) for i in e['inputs'])})":
                      ",".join(abi_type(o) for o in e.get("outputs", [])) for e in abi if e["type"] == "function"}
    return ABIS[name]

# The types a function is declared with beside the ones it was written with. A getter the
# file declares as a public variable has no header to read.
def declared_types(text, wanted, real):
    lines = text.split("\n")
    by_name = {sig.split("(")[0]: sel for sel, sig in wanted.items()}
    off = {}
    for f in functions_of(lines):
        unnamed = re.fullmatch(r"func_([0-9a-f]{8})", f["name"])
        sel = unnamed.group(1) if unnamed else by_name.get(f["name"])
        if sel is None: continue
        sig = wanted[sel]
        params, back = header_types(lines[f["from"]])
        want_params, want_back = sig[sig.index("(") + 1:-1], real.get(sig, "")
        if params != want_params or back != want_back:
            off[sig] = {"params": params, "returns": back, "real_returns": want_back}
    return off

def triage(job):
    name, version, kind, named = job
    tag = ".".join(x for x in [name, version, kind] if x)
    mode = "named" if named else "bare"
    code = os.path.join(DIR, tag + ".hex")
    env = dict(os.environ, EVMDEC_SIGS=SIGS)
    run = ran([BIN, "decompile", code] + ([] if named else ["--no-sigs"]), env)
    result = {"build": tag, "mode": mode, "contract": name, "functions": {}}
    if run.returncode != 0:
        result["failed"] = "decompile: " + run.stderr.strip()[-300:]
        return result
    text = run.stdout
    open(os.path.join(OUT, f"{tag}.{mode}.sol"), "w").write(text)
    target = newest(pragma(text))
    stub, refused, whole, mended = stubbed(text, target)
    result["whole"], result["mended"] = whole, mended
    if stub is None:
        result["failed"] = "the file does not compile outside a function: " + "; ".join(whole)[:400]
        result["refused"] = refused
        return result
    wanted = selectors(name)
    old = not in_vyper(name) and ver(version) < (0, 8, 0)
    result["types"] = declared_types(text, wanted, abis(name))
    path = os.path.join(OUT, f"{tag}.{mode}.stub.sol")
    open(path, "w").write(stub)
    # A contract built before 0.8 cuts an argument wider than its type, where a file built
    # now refuses the call. Such a build is compared on calls a caller would make.
    loose = ["--loose"] if old else []
    run = ran([BIN, "check", "--json", *loose, code, path], env)
    start = run.stdout.find("{")
    if start < 0:
        result["failed"] = "check: " + (run.stderr.strip() or run.stdout.strip())[-400:]
        result["refused"] = refused
        return result
    report = json.loads(run.stdout[start:])
    through = reach(text, refused)
    by_name = {sig.split("(")[0]: sel for sel, sig in wanted.items()}
    declared = {}
    for f in functions_of(text.split("\n")):
        unnamed = re.fullmatch(r"func_([0-9a-f]{8})", f["name"])
        sel = unnamed.group(1) if unnamed else by_name.get(f["name"])
        if sel: declared[sel] = f["name"]
    checked = {f["selector"][2:]: f for f in report["functions"] if "selector" in f}
    coded = kept_as_code(text)
    for sel, sig in sorted(wanted.items(), key=lambda kv: kv[1]):
        shown = declared.get(sel)
        entry = checked.get(sel)
        if shown in refused:
            status = {"is": "refused", "why": refused[shown]}
        elif shown in through:
            helpers = through[shown]
            reasons = sorted({m for h in helpers for m in refused.get(h, [])})
            status = {"is": "helper", "why": reasons, "via": helpers}
        elif entry is None:
            status = {"is": "absent"}
        elif entry.get("differs"):
            status = {"is": "differs", "why": entry["differs"]}
        elif coded.keys() & {shown, sig.split("(")[0], "func_" + sel}:
            noted = [coded[n] for n in (shown, sig.split("(")[0], "func_" + sel) if n in coded]
            status = {"is": "code", "why": noted[:1]}
        elif entry.get("unproven"):
            status = {"is": "unproven", "why": [entry["unproven"]]}
        else:
            status = {"is": "equal", "returned": entry["returned"], "runs": entry["runs"]}
        result["functions"][sig] = status
    rest = next((f for f in report["functions"] if "selector" not in f), None)
    bare_call = [n for n in ("fallback", "receive") if n in refused or n in through]
    if bare_call:
        why = sorted({m for n in bare_call for m in refused.get(n, [])})
        result["functions"]["no selector"] = {"is": "refused", "why": why}
    elif rest is not None and rest.get("differs"):
        result["functions"]["no selector"] = {"is": "differs", "why": rest["differs"]}
    result["branches"] = [report["branches_reached"], report["branches"]]
    return result

# The file the program checks itself: a function it could not write out plainly, or whose
# plain text did not do what the bytecode does, is left as its code.
def own(job):
    name, version, kind, named = job
    tag = ".".join(x for x in [name, version, kind] if x)
    mode = "named" if named else "bare"
    env = dict(os.environ, EVMDEC_SIGS=SIGS if named else "")
    code = os.path.join(DIR, tag + ".hex")
    try:
        run = subprocess.run([BIN, "checked", code] + ([] if named else ["--no-sigs"]),
                             capture_output=True, text=True, env=env, timeout=1800)
    except subprocess.TimeoutExpired:
        return {"build": tag, "mode": mode, "contract": name, "failed": "over 30 minutes", "functions": {}}
    result = {"build": tag, "mode": mode, "contract": name, "functions": {}, "exit": run.returncode}
    listed = re.search(r"built with solc .*?(?:: (.*))?$", run.stderr, re.M)
    if not listed:
        result["failed"] = run.stderr.strip()[-300:]
        return result
    open(os.path.join(OUT, f"{tag}.{mode}.checked.sol"), "w").write(run.stdout)
    plain = set((listed.group(1) or "").split(", "))
    kept = re.search(r"helpers they call are kept as their code: (.*)$", run.stderr, re.M)
    kept = {h: ["kept as code"] for h in kept.group(1).split(", ")} if kept else {}
    through = reach(run.stdout, kept)
    wanted = selectors(name)
    for sel, sig in wanted.items():
        shown = next((n for n in (sig.split("(")[0], "func_" + sel) if n in plain), None)
        if shown is None:
            result["functions"][sig] = {"is": "code"}
        elif shown in through:
            result["functions"][sig] = {"is": "helper", "via": through[shown]}
        else:
            result["functions"][sig] = {"is": "plain"}
    result["differs"] = re.findall(r"^(.*) DIFFERS: (.*)$", run.stderr, re.M)
    return result

# What the program finds a compiler would refuse, beside what solc refuses, function by
# function, in the text every function is first given. A function solc refuses and the
# program passes is one it would print as text no compiler takes.
def agree(job):
    name, version, kind, named = job
    tag = ".".join(x for x in [name, version, kind] if x)
    mode = "named" if named else "bare"
    code = os.path.join(DIR, tag + ".hex")
    env = dict(os.environ, EVMDEC_SIGS=SIGS)
    run = subprocess.run([BIN, "decompile", "--plain", code] + ([] if named else ["--no-sigs"]),
                         capture_output=True, text=True, env=env)
    result = {"build": tag, "mode": mode, "contract": name, "functions": {}}
    if run.returncode != 0:
        result["failed"] = "decompile: " + run.stderr.strip()[-300:]
        return result
    text = run.stdout
    path = os.path.join(OUT, f"{tag}.{mode}.plain.sol")
    open(path, "w").write(text)
    _, refused, whole, mended = stubbed(text, newest(pragma(text)))
    found = json.loads(subprocess.run([BIN, "refused", path], capture_output=True, text=True).stdout)
    lines, raw = text.split("\n"), text.encode()
    spans = functions_of(lines)
    here = {}
    for fault in found:
        line = raw[:fault["from"]].count(b"\n")
        inside = next((f["name"] for f in spans if f["from"] <= line <= f["to"]), "outside every function")
        here.setdefault(inside, fault["message"])
    direct = {n for n, why in refused.items() if not all(w.startswith("calls ") for w in why)} | set(mended)
    by_solc = direct | ({"outside every function"} if whole else set())
    # What called a function solc refused was emptied with it, so solc said nothing of it.
    unasked = set(refused) - direct
    for f in sorted(({f["name"] for f in spans} | set(here) | by_solc) - unasked):
        a, b = f in by_solc, f in here
        why = here.get(f) or (refused.get(f) or whole or ["a data location was missing"])[0]
        status = "both" if a and b else "solc" if a else "here" if b else "neither"
        result["functions"][f] = {"is": status, "why": [why] if a != b else []}
    return result

def counts(result):
    tally = {}
    for status in result["functions"].values():
        tally[status["is"]] = tally.get(status["is"], 0) + 1
    return tally

def run(args):
    os.makedirs(OUT, exist_ok=True)
    jobs = [(name, v, kind, named) for name in sources() if not args.only or name in args.only
            for v, kind in builds(name) for named in ([True, False] if not args.named else [True])]
    for name in {j[0] for j in jobs}: selectors(name)
    results = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for r in pool.map({"run": triage, "own": own, "agree": agree}[args.step], jobs):
            results.append(r)
            said = r.get("failed") or " ".join(f"{k}={v}" for k, v in sorted(counts(r).items()))
            print(f"{r['build']:34} {r['mode']:5} {said[:150]}", flush=True)
    json.dump(results, open(os.path.join(OUT, args.step + ".json"), "w"), indent=1)

MARK = {"equal": ".", "differs": "D", "refused": "R", "helper": "r", "absent": "-", "plain": ".", "code": "c", "unproven": "u",
        "both": ".", "neither": ".", "solc": "S", "here": "h"}

def short(reason):
    reason = re.sub(r"0x[0-9a-f]+", "0x..", reason)
    reason = re.sub(r"\b(func_[0-9a-f]{8}|[a-z_]+\d+|v\d+|arg\d+|stor_\d+)\b", "_", reason)
    return re.sub(r"\d+", "N", reason)[:110]

def report(args):
    results = json.load(open(os.path.join(OUT, args.of + ".json")))
    results = [r for r in results if not args.only or r["contract"] in args.only]
    total = {}
    for mode in ["named", "bare"]:
        for name in sorted({r["contract"] for r in results}):
            mine = [r for r in results if r["contract"] == name and r["mode"] == mode]
            if not mine: continue
            tags = [r["build"][len(name) + 1:] for r in mine]
            print(f"\n== {name}, {mode}: " + "  ".join(f"{i}={t}" for i, t in enumerate(tags)))
            for r in mine:
                if r.get("failed"): print(f"   {r['build']}: {r['failed'][:300]}")
            rows = sorted({sig for r in mine for sig in r["functions"]})
            for sig in rows:
                cells = "".join(MARK[r["functions"][sig]["is"]] if sig in r["functions"] else "?" for r in mine)
                if args.all or set(cells) - {"."}:
                    print(f"   {sig[:44]:44} {cells}")
            for r in mine:
                for status in r["functions"].values():
                    key = (mode, status["is"])
                    total[key] = total.get(key, 0) + 1
    print()
    for mode in ["named", "bare"]:
        row = {k[1]: v for k, v in total.items() if k[0] == mode}
        if row: print(f"{mode:5} " + "  ".join(f"{k}={v}" for k, v in sorted(row.items())) + f"  of {sum(row.values())}")
    if args.why:
        seen = {}
        for r in results:
            for sig, status in r["functions"].items():
                for reason in status.get("why", []) if status["is"] != "differs" else [status["why"]]:
                    key = (status["is"] if status["is"] != "helper" else "refused", short(reason))
                    seen.setdefault(key, []).append(f"{r['build']}/{r['mode']}:{sig}")
        for (kind, reason), places in sorted(seen.items(), key=lambda kv: -len(kv[1])):
            print(f"\n{len(places):4} {kind}: {reason}\n       e.g. {places[0]}")

BASELINE = os.path.join(DIR, "baseline.json")
WORSE = {"differs", "refused", "helper", "absent", "unproven", "solc"}
BETTER = {"equal"}

def tallies(step):
    found = {}
    for r in json.load(open(os.path.join(OUT, step + ".json"))):
        row = found.setdefault(r["mode"], {}).setdefault(r["contract"], {})
        if r.get("failed"): row["failed"] = row.get("failed", 0) + 1
        for status in r["functions"].values():
            row[status["is"]] = row.get(status["is"], 0) + 1
    return found

# The counts of the last run beside the ones kept in the repository. A contract with
# more functions that differ, are refused or are unproven, or with fewer that are equal
# as text, has got worse, and that fails. `--write` keeps the counts of this run.
def ratchet(args):
    now = {step: tallies(step) for step in ("run", "agree") if os.path.exists(os.path.join(OUT, step + ".json"))}
    if args.write:
        json.dump(now, open(BASELINE, "w"), indent=1, sort_keys=True)
        print(f"kept in {os.path.relpath(BASELINE, ROOT)}")
        return
    # Every step and contract the baseline holds has to have a result, and a contract it
    # does not hold yet is held to nothing differing: a new fixture cannot slip past.
    kept, worse = json.load(open(BASELINE)), []
    for step, modes in kept.items():
        for mode, contracts in modes.items():
            rows = now.get(step, {}).get(mode, {})
            for contract in sorted(set(contracts) | set(rows)):
                was, row = contracts.get(contract, {}), rows.get(contract)
                if row is None:
                    worse.append(f"{step} {mode} {contract}: no result")
                    continue
                for status in sorted(set(row) | set(was)):
                    a, b = was.get(status, 0), row.get(status, 0)
                    bad = (status in WORSE or status == "failed") and b > a or status in BETTER and b < a
                    if bad: worse.append(f"{step} {mode} {contract}: {status} was {a}, is {b}")
    for step, modes in now.items():
        for mode, contracts in modes.items():
            total = {}
            for row in contracts.values():
                for status, n in row.items(): total[status] = total.get(status, 0) + n
            print(f"{step:5} {mode:5} " + "  ".join(f"{k}={v}" for k, v in sorted(total.items())))
    for line in worse: print("WORSE", line)
    sys.exit(1 if worse else 0)

def main():
    p = argparse.ArgumentParser()
    p.add_argument("step", choices=["build", "min", "run", "own", "agree", "report", "ratchet"])
    p.add_argument("--write", action="store_true")
    p.add_argument("--of", default="run")
    p.add_argument("--only", nargs="*")
    p.add_argument("--named", action="store_true")
    p.add_argument("--jobs", type=int, default=os.cpu_count())
    p.add_argument("--all", action="store_true")
    p.add_argument("--why", action="store_true")
    args = p.parse_args()
    if args.step == "build": build(); build_min()
    elif args.step == "min": build_min()
    elif args.step == "report": report(args)
    elif args.step == "ratchet": ratchet(args)
    else: run(args)

if __name__ == "__main__":
    main()
