#!/usr/bin/env python3
# Contracts written at random, one for each seed, to find what the written fixtures did
# not think of. Each is built with a compiler chosen by the seed, decompiled with and
# without names, and the printed file is run beside the bytecode as `logic.py run` does.
# A seed always gives the same contract, so a fault it finds is found again.
import argparse, hashlib, json, os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import logic

OUT = os.path.join(logic.ROOT, "target", "gen")
BUILDS = [("0.6.12", ""), ("0.7.6", ""), ("0.7.6", "noopt"), ("0.8.4", ""), ("0.8.19", ""),
          ("0.8.26", ""), ("0.8.26", "noopt"), ("0.8.26", "ir"), ("0.8.39", ""), ("0.8.39", "ir")]
UINTS = ["uint8", "uint16", "uint32", "uint64", "uint128", "uint256"]
INTS = ["int8", "int64", "int256"]
VALUES = UINTS + INTS + ["address", "bool", "bytes32", "bytes4"]
# The seeds that have found a fault so far, each with a hash of the contract it wrote
# then: a change to the generator that writes another contract for the seed has to
# show. `--found` runs these alone, which is quick enough to hold every change to them.
# A seed that finds a new fault is added here.
FOUND = {
    3: "23cc141bda43", 17: "624638b77a6f", 25: "0d49440430cc", 30: "f260f928d352",
    38: "4ebf370cd401", 40: "788ca25bed01", 46: "7c01d3065a62", 56: "6dfd5e3b6baf",
    57: "5a61510a706f", 125: "5ddc861bd9d5", 131: "21566c7fa5d5", 141: "456fb18bab7d",
    158: "0c19d7c0f248", 163: "1ec91a756521", 164: "5a223e439f70", 166: "273bdab6a3f4",
    186: "3a26fe967c88", 213: "c42aeba11880", 218: "8d3b6e844bed", 239: "8257d1085789",
    242: "4c4ee890c9cc", 243: "129a93534870", 340: "2978061f06ba", 527: "9a4adb46dd8a",
    633: "9c03d0e6d14d", 643: "33a3f2f54bd0", 675: "b22f029a1806", 688: "88ed2cd562c4",
    703: "866686034aa6", 746: "02e2e2d279b1", 753: "a8e07027e7d6", 773: "b7217e8de9c2",
    801: "03b0ce7a8e61", 944: "4d0b9460d3f6", 1019: "4cf17539f209", 1123: "8b4a2a4d91ff",
    1183: "b1b51d628dfb", 1200: "9b11787f907d", 1287: "dffeba783dae", 1443: "3959f5a9d1b4",
    1453: "2744b71abf57",
}

def bits(ty): return int(re.sub(r"\D", "", ty))
def is_int(ty): return ty.startswith(("uint", "int"))

class Maker:
    def __init__(self, seed, checked):
        self.r = random.Random(seed)
        # Which values of an event are indexed is drawn apart from the rest, so that a
        # seed kept for the fault it found still writes the functions it wrote then.
        self.marks = random.Random(seed * 7919 + 1)
        self.checked = checked
        self.state, self.maps, self.lists, self.events = [], [], [], []
        self.locals = 0

    def pick(self, items): return self.r.choice(items)

    def literal(self, ty):
        if ty == "bool": return self.pick(["true", "false"])
        if ty == "address": return "address(" + self.pick(["0", "1", "0xdead", "0xBEEF"]).lower() + ")"
        if ty == "bytes32": return "bytes32(uint256(" + str(self.r.randrange(1 << 64)) + "))"
        if ty == "bytes4": return "bytes4(0x" + "%08x" % self.r.randrange(1 << 32) + ")"
        top = (1 << bits(ty)) - 1 if ty.startswith("uint") else (1 << (bits(ty) - 1)) - 1
        value = self.pick([0, 1, 2, 3, 7, 10, 100, top, top - 1, self.r.randrange(top + 1)])
        # A bare number has no type until it meets one, and two of them work out
        # to a number no type holds. Each is given its type where it stands.
        if ty.startswith("int") and self.r.random() < 0.3 and value: return f"{ty}(-{value})"
        return f"{ty}({value})"

    def names(self, ty, scope):
        return [n for n, t in scope if t == ty]

    def cast(self, ty, scope, depth):
        other = self.pick([t for t in UINTS + INTS if t != ty])
        inner = self.expr(other, scope, depth - 1)
        # 0.8 changes one thing at a time: the width, then the sign.
        if ty.startswith("uint") != other.startswith("uint"):
            same = ("uint" if other.startswith("uint") else "int") + str(bits(ty))
            inner = f"{same}({inner})" if same != other else inner
        return f"{ty}({inner})"

    def expr(self, ty, scope, depth=2):
        known = self.names(ty, scope)
        if depth <= 0 or self.r.random() < 0.25:
            return self.pick(known) if known and self.r.random() < 0.8 else self.literal(ty)
        a = lambda t=ty: self.expr(t, scope, depth - 1)
        if is_int(ty):
            small = self.expr("uint8", scope, 0)
            ways = [lambda: f"({a()} + {a()})", lambda: f"({a()} - {a()})", lambda: f"({a()} * {a()})",
                    lambda: f"({a()} / {a()})", lambda: f"({a()} % {a()})", lambda: f"({a()} & {a()})",
                    lambda: f"({a()} | {a()})", lambda: f"({a()} ^ {a()})", lambda: self.cast(ty, scope, depth),
                    lambda: f"({a('bool')} ? {a()} : {a()})", lambda: f"({a()} >> ({small} % 8))"]
            if ty.startswith("uint"): ways.append(lambda: f"({a()} << ({small} % 8))")
            if ty == "uint256":
                ways += [lambda: "block.timestamp", lambda: f"uint256(uint160({a('address')}))", lambda: f"uint256({a('bytes32')})"]
                ways += [lambda m=m: f"{m[0]}[{a(m[1])}]" for m in self.maps if m[2] == "uint256"]
                ways += [lambda l=l: f"{l}.length" for l in self.lists]
            return self.pick(ways)()
        if ty == "bool":
            num = self.pick(UINTS + INTS)
            ways = [lambda: f"({a(num)} < {a(num)})", lambda: f"({a(num)} >= {a(num)})", lambda: f"({a(num)} == {a(num)})",
                    lambda: f"({a('address')} != {a('address')})", lambda: f"(!{a()})", lambda: f"({a()} && {a()})",
                    lambda: f"({a()} || {a()})", lambda: f"({a('bytes32')} == {a('bytes32')})"]
            return self.pick(ways)()
        if ty == "address":
            return self.pick([lambda: "msg.sender", lambda: f"address(uint160({a('uint256')}))", lambda: self.pick(known) if known else "msg.sender"])()
        if ty == "bytes32":
            return self.pick([lambda: f"keccak256(abi.encode({a('uint256')}, {a('address')}))", lambda: f"bytes32({a('uint256')})",
                              lambda: f"bytes32({a('bytes4')})", lambda: self.pick(known) if known else self.literal(ty)])()
        return self.pick([lambda: f"bytes4({a('bytes32')})", lambda: "msg.sig", lambda: self.pick(known) if known else self.literal(ty)])()

    def statement(self, scope, pad, depth=2):
        ways = [self.store, self.store, self.store, self.guard, self.update]
        if self.maps: ways += [self.keyed, self.keyed]
        if self.lists: ways.append(self.listed)
        if self.events: ways.append(self.logged)
        if depth > 0: ways += [self.branch, self.loop]
        if self.locals < 3: ways.append(self.local)
        return self.pick(ways)(scope, pad, depth)

    def store(self, scope, pad, depth):
        name, ty = self.pick(self.state)
        return f"{pad}{name} = {self.expr(ty, scope)};\n"

    def update(self, scope, pad, depth):
        name, ty = self.pick([s for s in self.state if is_int(s[1])] or [("s0", "uint256")])
        return f"{pad}{name} {self.pick(['+=', '-=', '*=', '|=', '&='])} {self.expr(ty, scope)};\n"

    def guard(self, scope, pad, depth):
        text = self.pick(["", ', "no"', ', "a reason that is longer than thirty-two bytes long"'])
        return f"{pad}require({self.expr('bool', scope)}{text});\n"

    def keyed(self, scope, pad, depth):
        name, key, value = self.pick(self.maps)
        op = self.pick(["=", "+=", "-="]) if is_int(value) else "="
        return f"{pad}{name}[{self.expr(key, scope, 1)}] {op} {self.expr(value, scope)};\n"

    def listed(self, scope, pad, depth):
        name = self.pick(self.lists)
        return self.pick([f"{pad}{name}.push({self.expr('uint256', scope)});\n",
                          f"{pad}if ({name}.length > 0) {name}.pop();\n",
                          f"{pad}if ({name}.length > 0) {name}[{self.expr('uint256', scope, 1)} % {name}.length] = {self.expr('uint256', scope)};\n"])

    def logged(self, scope, pad, depth):
        name, types = self.pick(self.events)
        return f"{pad}emit {name}({', '.join(self.expr(t, scope, 1) for t in types)});\n"

    def branch(self, scope, pad, depth):
        then = self.statement(scope, pad + "    ", depth - 1)
        other = self.statement(scope, pad + "    ", depth - 1) if self.r.random() < 0.5 else ""
        tail = f"{pad}}} else {{\n{other}{pad}}}\n" if other else f"{pad}}}\n"
        return f"{pad}if ({self.expr('bool', scope)}) {{\n{then}{tail}"

    def loop(self, scope, pad, depth):
        i = f"i{self.r.randrange(1000)}"
        body = self.statement(scope + [(i, "uint256")], pad + "    ", depth - 1)
        return f"{pad}for (uint256 {i} = 0; i_ < ({self.expr('uint8', scope, 0)} % 4); {i}++) {{\n{body}{pad}}}\n".replace("i_", i)

    def local(self, scope, pad, depth):
        ty = self.pick(VALUES)
        name = f"t{self.locals}"
        self.locals += 1
        line = f"{pad}{ty} {name} = {self.expr(ty, scope)};\n"
        scope.append((name, ty))
        return line

    def contract(self, name):
        r = self.r
        for i in range(r.randrange(4, 9)):
            self.state.append((f"s{i}", self.pick(VALUES)))
        for i in range(r.randrange(1, 4)):
            self.maps.append((f"m{i}", self.pick(["address", "uint256", "bytes32"]), self.pick(["uint256", "uint64", "bool", "address"])))
        for i in range(r.randrange(0, 3)):
            self.lists.append(f"l{i}")
        for i in range(r.randrange(1, 3)):
            self.events.append((f"E{i}", [self.pick(VALUES) for _ in range(r.randrange(1, 4))]))
        out = f"// SPDX-License-Identifier: MIT\npragma solidity >=0.6.0 <0.9.0;\n\ncontract {name} {{\n"
        out += "".join(f"    {ty} public {n};\n" for n, ty in self.state)
        out += "".join(f"    mapping({k} => {v}) public {n};\n" for n, k, v in self.maps)
        out += "".join(f"    uint256[] public {n};\n" for n in self.lists)
        indexed = lambda ty: ty + (" indexed" if self.marks.randrange(3) == 0 else "")
        out += "".join(f"    event {n}({', '.join(indexed(ty) for ty in types)});\n" for n, types in self.events)
        for i in range(r.randrange(6, 11)):
            params = [(f"p{j}", self.pick(VALUES)) for j in range(r.randrange(0, 4))]
            scope, self.locals = list(self.state) + params, 0
            given = self.pick(VALUES) if r.random() < 0.6 else None
            pays = " payable" if r.random() < 0.15 else ""
            body = "".join(self.statement(scope, "        ") for _ in range(r.randrange(1, 5)))
            if self.checked and r.random() < 0.3:
                inner = "".join(self.statement(scope, "            ", 1) for _ in range(r.randrange(1, 3)))
                body += f"        unchecked {{\n{inner}        }}\n"
            if pays: body += f"        s0 = {self.expr(self.state[0][1], scope + [('uint256(msg.value)', 'uint256')])};\n"
            if given: body += f"        return {self.expr(given, scope)};\n"
            back = f" returns ({given})" if given else ""
            listed = ", ".join(f"{ty} {n}" for n, ty in params)
            out += f"\n    function f{i}({listed}) external{pays}{back} {{\n{body}    }}\n"
        return out + "}\n"

# A seed is built once, and the code is then decompiled with its names and without.
def one(seed):
    version, kind = BUILDS[seed % len(BUILDS)]
    name = f"G{seed}"
    tag = f"{name}.{version}{'.' + kind if kind else ''}"
    source = Maker(seed, logic.ver(version) >= (0, 8, 0)).contract(name)
    if FOUND.get(seed, written(source)) != written(source):
        return [{"build": tag, "mode": "named", "functions": {},
                 "failed": "the generator no longer writes the contract that found a fault"}]
    path = os.path.join(OUT, name + ".sol")
    open(path, "w").write(source)
    flags = [] if kind == "noopt" else ["--optimize", "--optimize-runs", "200"]
    flags += ["--via-ir"] if kind == "ir" else []
    built = subprocess.run([logic.solc(version), "--combined-json", "bin-runtime,hashes,abi", *flags, path], capture_output=True, text=True)
    if built.returncode != 0:
        return [{"build": tag, "mode": "named", "functions": {}, "skipped": built.stderr.strip().split("\n")[0][:200]}]
    made = next(c for key, c in json.loads(built.stdout)["contracts"].items() if key.endswith(":" + name))
    code = os.path.join(OUT, tag + ".hex")
    open(code, "w").write(made["bin-runtime"] + "\n")
    sigs = os.path.join(OUT, tag + ".sigs")
    events = logic.abi_names(made["abi"], "event")
    open(sigs, "w").write("\n".join(sorted(made["hashes"])) + "\n# events\n" + "\n".join(events) + "\n")
    env = dict(os.environ, EVMDEC_SIGS=sigs)
    old = logic.ver(version) < (0, 8, 0)
    return [compared(tag, code, env, old, named, made["hashes"]) for named in (True, False)]

def written(source): return hashlib.sha256(source.encode()).hexdigest()[:12]

def compared(tag, code, env, old, named, hashes):
    result = {"build": tag, "mode": "named" if named else "bare", "functions": {}}
    run = logic.ran([logic.BIN, "decompile", "--exact", code] + ([] if named else ["--no-sigs"]), env)
    if run.returncode != 0:
        result["failed"] = "decompile: " + run.stderr.strip()[-200:]
        return result
    printed = os.path.join(OUT, f"{tag}.{result['mode']}.sol")
    open(printed, "w").write(run.stdout)
    loose = ["--loose"] if old else []
    run = logic.ran([logic.BIN, "check", "--json", *loose, code, printed], env)
    start = run.stdout.find("{")
    if start < 0:
        result["failed"] = "check: " + (run.stderr.strip() or run.stdout.strip())[-300:]
        return result
    coded = logic.kept_as_code(open(printed).read())
    for f in json.loads(run.stdout[start:])["functions"]:
        sig = f["signature"]
        short = sig.split("(")[0]
        selector = f.get("selector", "0x")[2:]
        if f.get("differs"): status = {"is": "differs", "why": f["differs"]}
        elif coded.keys() & {short, "func_" + selector}: status = {"is": "code"}
        elif f.get("unproven"): status = {"is": "unproven"}
        else: status = {"is": "equal"}
        result["functions"][sig] = status
        hashes = {s: h for s, h in hashes.items() if h != selector}
    # A function the decompiler never found is compared with nothing, and has to show.
    for sig in hashes: result["functions"][sig] = {"is": "differs", "why": "absent from the printed file"}
    return result

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--seeds", type=int, default=100)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--jobs", type=int, default=os.cpu_count())
    p.add_argument("--found", action="store_true")
    args = p.parse_args()
    os.makedirs(OUT, exist_ok=True)
    seeds = FOUND if args.found else range(args.start, args.start + args.seeds)
    total, bad = {}, []
    with ThreadPoolExecutor(args.jobs) as pool:
        for r in (r for both in pool.map(one, seeds) for r in both):
            for key in ("skipped", "failed"):
                if key in r:
                    total[key] = total.get(key, 0) + 1
                    if key == "failed" or args.found: bad.append(f"{r['build']} {r['mode']}: {r[key]}")
            for sig, status in r["functions"].items():
                total[status["is"]] = total.get(status["is"], 0) + 1
                if status["is"] == "differs": bad.append(f"{r['build']} {r['mode']} {sig}: {status['why'][:260]}")
    for line in bad: print(line)
    print("  ".join(f"{k}={v}" for k, v in sorted(total.items())))
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
