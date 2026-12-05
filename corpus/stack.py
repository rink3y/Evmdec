#!/usr/bin/env python3
# How deep solc reaches into the stack, measured, beside what crates/decompiler/src/depth.rs
# says. Each probe is a function with k locals and one statement. The most locals solc
# builds it with has to be no fewer than the most the program lets through, or the program
# passes a function a compiler refuses.
import json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import logic
PRE = """    uint256 s;
    uint256[] arr;
    mapping(uint256 => uint256) m;
    mapping(uint256 => mapping(uint256 => uint256)) mm;
    struct P { uint256 x; uint256 y; }
    mapping(uint256 => P) ps;
    event E3(uint256 a, uint256 b, uint256 c);
    error Bad(uint256 a, uint256 b);
    modifier guarded(uint256 q) {
        uint256 w = q;
        require(w == s);
        _;
    }
    function g1(uint256 a) internal view returns (uint256) {
        return a + s;
    }
    function g2(uint256 a, uint256 b) internal view returns (uint256) {
        return a + b + s;
    }
    function g3(uint256 a, uint256 b, uint256 c) internal view returns (uint256, uint256) {
        return (a + b, c + s);
    }
"""
def text(body, version="0.8.26"):
    return f"pragma solidity {version};\ninterface I {{ function f2(uint256 a, uint256 b) external returns (uint256); }}\ncontract C {{\n{PRE}{body}\n}}\n"
def solc_ok(body, version, opt=False):
    ask = {"language": "Solidity", "sources": {"c.sol": {"content": text(body, version)}},
           "settings": {"optimizer": {"enabled": opt, "runs": 200}, "outputSelection": {"*": {"*": ["evm.deployedBytecode.object"]}}}}
    run = subprocess.run([logic.solc(version), "--standard-json"], input=json.dumps(ask), capture_output=True, text=True)
    errs = [e for e in json.loads(run.stdout).get("errors", []) if e["severity"] == "error"]
    if errs and "Stack too deep" not in errs[0]["message"]: return "OTHER: " + errs[0]["message"][:100]
    return not errs
def ours_ok(body):
    with tempfile.NamedTemporaryFile("w", suffix=".sol", delete=False) as f:
        f.write(text(body))
    run = subprocess.run([logic.BIN, "refused", f.name], capture_output=True, text=True)
    os.remove(f.name)
    found = json.loads(run.stdout)
    other = [f["message"] for f in found if "Stack too deep" not in f["message"]]
    if other: return "OTHER: " + other[0][:100]
    return not found
def limit(ok, make, top=22):
    best = 0
    for k in range(1, top):
        r = ok(make(k))
        if isinstance(r, str): return r
        if r: best = k
        else: break
    return best
loc = lambda k: " ".join(f"uint256 l{i};" for i in range(k))
def F(stmt, head="function f(address t) external", pre=""):
    return lambda k: f"    {head} {{\n        {loc(k)}\n        {pre}{stmt}\n    }}"
probes = {
 "s = l0": F("s = l0;"),
 "l0 = s": F("l0 = s; s = l0;"),
 "s = l0 + 1": F("s = l0 + 1;"),
 "s = 1 + l0": F("s = 1 + l0;"),
 "s = l0 + s * 2": F("s = l0 + s * 2;"),
 "s = (l0 + s) * (s + 2)": F("s = (l0 + s) * (s + 2);"),
 "s = (s + 2) * (l0 + s)": F("s = (s + 2) * (l0 + s);"),
 "s = l0 > 1 && s > 2 ? 1 : 2": F("s = l0 > 1 && s > 2 ? 1 : 2;"),
 "s = s > 2 && l0 > 1 ? 1 : 2": F("s = s > 2 && l0 > 1 ? 1 : 2;"),
 "s = s > 1 ? l0 : 2": F("s = s > 1 ? l0 : 2;"),
 "s = !(l0 == 1) ? 1 : 2": F("s = !(l0 == 1) ? 1 : 2;"),
 "s = uint256(uint8(l0))": F("s = uint256(uint8(l0));"),
 "s = ~l0": F("s = ~l0;"),
 "l0 += s": F("l0 += s;"),
 "l0++": F("l0++;"),
 "l0 = l0 + l1": F("l0 = l0 + s;"),
 "s = g1(l0)": F("s = g1(l0);"),
 "s = g2(s, l0)": F("s = g2(s, l0);"),
 "s = g2(l0, s)": F("s = g2(l0, s);"),
 "s = g2(g1(s), g1(l0))": F("s = g2(g1(s), g1(l0));"),
 "s = g1(s) + g1(l0)": F("s = g1(s) + g1(l0);"),
 "s = g1(l0) + g1(s)": F("s = g1(l0) + g1(s);"),
 "(l0, s) = g3(s,s,s)": F("(l0, s) = g3(s, s, s);"),
 "ecrecover(.., l0)": F("t = ecrecover(bytes32(s), uint8(s), bytes32(s), bytes32(l0));"),
 "ecrecover(l0, ..)": F("t = ecrecover(bytes32(l0), uint8(s), bytes32(s), bytes32(s));"),
 "P memory p = P(s, l0)": F("P memory p = P(s, l0); s = p.x;"),
 "P memory p = P(l0, s)": F("P memory p = P(l0, s); s = p.x;"),
 "sha256(abi.encode(l0))": F("s = uint256(sha256(abi.encode(s, l0)));"),
 "s = l0 == 1 || s == 2 ? 1 : 2": F("s = l0 == 1 || s == 2 ? 1 : 2;"),
 "arr.pop() + l0 after": F("arr.pop(); s = l0;"),
 "t.staticcall(abi.encode(l0))": F("(bool ok, bytes memory out) = t.staticcall(abi.encode(l0)); require(ok); s = out.length;"),
 "abi.decode": F("(uint256 a, uint256 b) = abi.decode(msg.data[4:], (uint256, uint256)); s = a + b + l0;"),
 "asm switch": F("assembly { switch s.slot case 0 { sstore(0, l0) } default { sstore(1, 2) } }"),
 "unchecked block": F("unchecked { s = l0 * 3 + 1; }"),
 "header: k uint + bytes calldata": lambda k: f"    function f({', '.join(f'uint256 a{i}' for i in range(k))}, bytes calldata c) external {{\n        s = c.length;\n    }}",
 "header: bytes calldata + k uint": lambda k: f"    function f(bytes calldata c, {', '.join(f'uint256 a{i}' for i in range(k))}) external {{\n        s = c.length;\n    }}",
 "header: k uint + 2 bytes calldata": lambda k: f"    function f({', '.join(f'uint256 a{i}' for i in range(k))}, bytes calldata c, bytes calldata d) external {{\n        s = c.length + d.length;\n    }}",
 "header: k uint + uint[] calldata": lambda k: f"    function f({', '.join(f'uint256 a{i}' for i in range(k))}, uint256[] calldata c) external {{\n        s = c.length;\n    }}",
 "header: k uint + bytes memory": lambda k: f"    function f({', '.join(f'uint256 a{i}' for i in range(k))}, bytes memory c) external {{\n        s = c.length;\n    }}",
 "returns: k uint + bytes memory": lambda k: f"    function f() external view returns ({', '.join('uint256' for i in range(k))}, bytes memory) {{\n        bytes memory b;\n        return ({', '.join('s' for i in range(k))}, b);\n    }}",
 "returns: k uint + 2 bytes memory": lambda k: f"    function f() external view returns ({', '.join('uint256' for i in range(k))}, bytes memory, bytes memory) {{\n        bytes memory b;\n        return ({', '.join('s' for i in range(k))}, b, b);\n    }}",
 "encode: k uint + bytes memory": lambda k: f"    function f() external view returns (bytes memory) {{\n        bytes memory b;\n        return abi.encode({', '.join('s' for i in range(k))}, b);\n    }}",
 "encode: k uint + bytes calldata": lambda k: f"    function f(bytes calldata c) external view returns (bytes memory) {{\n        return abi.encode({', '.join('s' for i in range(k))}, c);\n    }}",
 "encodePacked: k uint + bytes calldata": lambda k: f"    function f(bytes calldata c) external view returns (bytes memory) {{\n        return abi.encodePacked({', '.join('s' for i in range(k))}, c);\n    }}",
 "encode: k uint": lambda k: f"    function f() external view returns (bytes memory) {{\n        return abi.encode({', '.join('s' for i in range(k))});\n    }}",
 "I.call k args": lambda k: f"    function f(address t) external {{\n        (bool ok, ) = t.call(abi.encodeWithSelector(bytes4(0x12345678), {', '.join('s' for i in range(k))}));\n        require(ok);\n    }}",
 "emit k args": lambda k: f"    event Ek({', '.join('uint256' for i in range(k))});\n    function f() external {{\n        emit Ek({', '.join('s' for i in range(k))});\n    }}",
 "revert k args": lambda k: f"    error Rk({', '.join('uint256' for i in range(k))});\n    function f() external view {{\n        revert Rk({', '.join('s' for i in range(k))});\n    }}",
 "struct ctor k fields": lambda k: f"    struct Sk {{ {' '.join(f'uint256 f{i};' for i in range(k))} }}\n    function f() external view returns (uint256) {{\n        Sk memory q = Sk({', '.join('s' for i in range(k))});\n        return q.f0;\n    }}",
 "internal call k args": lambda k: f"    function gk({', '.join(f'uint256 a{i}' for i in range(k))}) internal pure returns (uint256) {{\n        return a0;\n    }}\n    function f() external {{\n        s = gk({', '.join('s' for i in range(k))});\n    }}",
 "iface call k args": lambda k: f"    function f(address t) external {{\n        IK(t).fk({', '.join('s' for i in range(k))});\n    }}\n}}\ninterface IK {{ function fk({', '.join(f'uint256 a{i}' for i in range(k))}) external;",
 "iface call k args + bytes": lambda k: f"    function f(address t, bytes calldata c) external {{\n        IK(t).fk({', '.join('s' for i in range(k))}, c);\n    }}\n}}\ninterface IK {{ function fk({', '.join(f'uint256 a{i}' for i in range(k))}, bytes calldata c) external;",
 "iface call returns k": lambda k: f"    function f(address t) external {{\n        IK(t).fk();\n    }}\n}}\ninterface IK {{ function fk() external returns ({', '.join('uint256' for i in range(k))});",
 "emit k args + bytes": lambda k: f"    event Ek({', '.join('uint256' for i in range(k))}, bytes b);\n    function f(bytes calldata c) external {{\n        emit Ek({', '.join('s' for i in range(k))}, c);\n    }}",
 "encodePacked: k uint": lambda k: f"    function f() external view returns (bytes memory) {{\n        return abi.encodePacked({', '.join('s' for i in range(k))});\n    }}",
 "encodePacked: k uint + bytes memory": lambda k: f"    function f() external view returns (bytes memory) {{\n        bytes memory b;\n        return abi.encodePacked({', '.join('s' for i in range(k))}, b);\n    }}",
 "encodePacked: k bytes memory": lambda k: f"    function f() external view returns (bytes memory) {{\n        bytes memory b;\n        return abi.encodePacked({', '.join('b' for i in range(k))});\n    }}",
 "encode: k bytes calldata": lambda k: f"    function f(bytes calldata c) external view returns (bytes memory) {{\n        return abi.encode({', '.join('c' for i in range(k))});\n    }}",
 "if/else nested decl": F("if (s > 1) { uint256 q = l0; s = q; } else { uint256 w = s + l0; s = w; }"),
 "(s, l0) = g3(s,s,1)": F("(s, l0) = g3(s, s, 1);"),
 "(uint a, uint b) = g3(l0..)": F("(uint256 a, uint256 b) = g3(s, s, l0); s = a + b;"),
 "s = m[l0]": F("s = m[l0];"),
 "m[l0] = s": F("m[l0] = s;"),
 "m[s] = l0": F("m[s] = l0;"),
 "m[l0] += s": F("m[l0] += s;"),
 "s = mm[s][l0]": F("s = mm[s][l0];"),
 "mm[s][l0] = s": F("mm[s][l0] = s;"),
 "mm[l0][s] = s": F("mm[l0][s] = s;"),
 "s = arr[l0]": F("s = arr[l0];"),
 "arr[l0] = s": F("arr[l0] = s;"),
 "arr.push(l0)": F("arr.push(l0);"),
 "s = ps[l0].y": F("s = ps[l0].y;"),
 "ps[l0].y = s": F("ps[l0].y = s;"),
 "ps[s].y = l0": F("ps[s].y = l0;"),
 "require(l0 == s)": F("require(l0 == s);"),
 "require(s == l0, 'x')": F("require(s == l0, \"x\");"),
 "if (l0 > s) s = 1": F("if (l0 > s) { s = 1; }"),
 "while (l0 > s) s++": F("while (l0 > s) { s++; }"),
 "for (uint i; i < l0; i++) s += i": F("for (uint256 i = 0; i < l0; i++) { s += i; }"),
 "for body reads l0": F("for (uint256 i = 0; i < 3; i++) { s += l0 + i; }"),
 "block local then l0": F("{ uint256 z = s; s = z + l0; }"),
 "block local written l0": F("{ uint256 z = s; l0 = z; } s = l0;"),
 "keccak(abi.encode(s, l0))": F("s = uint256(keccak256(abi.encode(s, l0)));"),
 "keccak(abi.encodePacked(l0, s))": F("s = uint256(keccak256(abi.encodePacked(l0, s)));"),
 "emit E3(s, s, l0)": F("emit E3(s, s, l0);"),
 "emit E3(l0, s, s)": F("emit E3(l0, s, s);"),
 "revert Bad(s, l0)": F("if (s > 1) revert Bad(s, l0);"),
 "t.call{value: l0}('')": F("(bool ok, ) = t.call{value: l0}(\"\"); require(ok);"),
 "t.call(abi.encode(l0))": F("(bool ok, ) = t.call(abi.encode(s, l0)); require(ok);"),
 "I(t).f2(s, l0)": F("s = I(t).f2(s, l0);"),
 "I(t).f2(l0, s)": F("s = I(t).f2(l0, s);"),
 "payable(t).transfer(l0)": F("payable(t).transfer(l0);"),
 "s = t.balance + l0": F("s = t.balance + l0;"),
 "s = l0 + t.balance": F("s = l0 + t.balance;"),
 "s = block.timestamp - l0": F("s = block.timestamp - l0;"),
 "asm: l0 := 1": F("assembly { l0 := 1 } s = l0;"),
 "asm: sstore(0, l0)": F("assembly { sstore(0, l0) }"),
 "asm: sstore(0, add(l0, 1))": F("assembly { sstore(0, add(l0, 1)) }"),
 "asm: sstore(add(l0, 1), 2)": F("assembly { sstore(add(l0, 1), 2) }"),
 "asm: let x := 1 sstore(x, l0)": F("assembly { let x := 1 let y := 2 sstore(add(x, y), l0) }"),
 "return l0 (1 ret)": F("return l0;", head="function f(address t) external view returns (uint256)"),
 "return (l0, s) (2 ret)": F("return (l0, s);", head="function f(address t) external view returns (uint256, uint256)"),
 "return (s, l0) (2 ret)": F("return (s, l0);", head="function f(address t) external view returns (uint256, uint256)"),
 "named ret r = l0": F("r = l0;", head="function f(address t) external view returns (uint256 r)"),
 "return s with locals": F("return s;", head="function f(address t) external view returns (uint256)"),
 "param read (t) with locals": F("s = uint256(uint160(t));"),
 "bytes calldata param + locals": F("s = c.length + l0;", head="function f(bytes calldata c) external"),
 "bytes calldata param read": F("s = c.length;", head="function f(bytes calldata c) external"),
 "internal fn locals": lambda k: f"    function h(uint256 a, uint256 b) internal returns (uint256 r) {{\n        {loc(k)}\n        r = a + l0;\n    }}\n    function f() external {{\n        s = h(1, 2);\n    }}",
 "internal fn locals read a": lambda k: f"    function h(uint256 a, uint256 b) internal returns (uint256 r) {{\n        {loc(k)}\n        r = a + b;\n        l0 = r;\n    }}\n    function f() external {{\n        s = h(1, 2);\n    }}",
 "modifier with local": F("s = l0;", head="function f(address t) external guarded(1)"),
 "modifier, param read": F("s = uint256(uint160(t)) + l0;", head="function f(address t) external guarded(1)"),
 "decl init reads l0": F("uint256 z = l0 + s; s = z;"),
 "decl tuple init": F("(uint256 a, uint256 b) = (l0, s); s = a + b;"),
 "bytes memory local": F("bytes memory bm = abi.encode(l0); s = bm.length;"),
 "new bytes(l0)": F("bytes memory bm = new bytes(l0); s = bm.length;"),
 "delete m[l0]": F("delete m[l0];"),
 "s = l0 ** 2 << s": F("s = l0 ** 2 << s;"),
 "s = addmod(s, s, l0)": F("s = addmod(s, s, l0);"),
 "s = addmod(l0, s, s)": F("s = addmod(l0, s, s);"),
}
def row(item):
    name, make = item
    new = limit(lambda body: solc_ok(body, "0.8.26"), make)
    old = limit(lambda body: solc_ok(body, "0.8.4"), make)
    return name, new, old, limit(ours_ok, make)

def main():
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        rows = list(pool.map(row, probes.items()))
    passed_too_many, unmeasured = 0, 0
    for name, new, old, ours in rows:
        # 0.8.4 cannot build one of the probes at all, which says nothing of its reach.
        solc = min(x for x in (new, old) if isinstance(x, int)) if isinstance(new, int) else new
        if not isinstance(solc, int) or not isinstance(ours, int):
            said, unmeasured = "NOT MEASURED", unmeasured + 1
        elif ours > solc:
            said, passed_too_many = "PASSES A FUNCTION SOLC REFUSES", passed_too_many + 1
        else:
            said = "" if ours == solc else f"refuses {solc - ours} more than solc"
        print(f"{name:38} solc {solc!s:>3}  here {ours!s:>3}  {said}")
    print(f"probes {len(rows)}, passed where solc refuses: {passed_too_many}, not measured: {unmeasured}")
    sys.exit(1 if passed_too_many or unmeasured else 0)

if __name__ == "__main__":
    main()
