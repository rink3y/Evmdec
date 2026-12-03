// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Checked and unchecked arithmetic side by side,
// and the places where one feeds the other. The question for each function is the same:
// does the decompiled text wrap where the code wraps, and revert where the code reverts?
pragma solidity >=0.8.0 <0.9.0;

contract Unchecked08 {
    mapping(address => uint256) public bal;
    uint256 public total;
    uint128 public total128;
    uint64 public t64;
    uint8 public small;
    int256 public signed;
    uint256 public last;

    // An unchecked result that a checked operation then uses.
    function mulThenCheckedSub(uint256 n, uint256 each) external {
        uint256 t;
        unchecked { t = n * each; }
        bal[msg.sender] -= t;
    }

    function mulThenRequire(uint256 n, uint256 each) external {
        uint256 t;
        unchecked { t = n * each; }
        require(bal[msg.sender] >= t, "insufficient");
        unchecked { bal[msg.sender] -= t; }
    }

    function addThenCheckedAdd(uint256 a, uint256 b) external view returns (uint256) {
        uint256 s;
        unchecked { s = a + b; }
        return s + total;
    }

    function addThenCheckedMul(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        uint256 s;
        unchecked { s = a + b; }
        return s * c;
    }

    function checkedThenUnchecked(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        uint256 s = a + b;
        unchecked { return s * c; }
    }

    function mulThenCheckedAdd(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        uint256 p;
        unchecked { p = a * b; }
        return p + c;
    }

    function addThenUncheckedSub(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        uint256 s = a + b;
        uint256 d;
        unchecked { d = s - c; }
        return d;
    }

    function subThenCompare(uint256 a, uint256 b) external pure returns (bool) {
        unchecked { return a - b > 10; }
    }

    function uncheckedInRequire(uint256 a, uint256 b) external {
        unchecked { require(a + b >= a, "overflow"); }
        total = a;
    }

    // Twins.
    function incUnchecked() external { unchecked { total++; } }
    function incChecked() external { total++; }
    function decUnchecked() external { unchecked { total--; } }
    function decChecked() external { total--; }

    function loopUnchecked(uint256 n) external pure returns (uint256 s) {
        require(n <= 40, "too many");
        for (uint256 i; i < n; ) {
            s += i;
            unchecked { ++i; }
        }
    }

    function loopChecked(uint256 n) external pure returns (uint256 s) {
        require(n <= 40, "too many");
        for (uint256 i; i < n; ++i) {
            s += i;
        }
    }

    function add8Unchecked(uint8 a, uint8 b) external pure returns (uint8) { unchecked { return a + b; } }
    function add8Checked(uint8 a, uint8 b) external pure returns (uint8) { return a + b; }
    function mul64Unchecked(uint64 a, uint64 b) external pure returns (uint64) { unchecked { return a * b; } }
    function mul64Checked(uint64 a, uint64 b) external pure returns (uint64) { return a * b; }
    function sub32Unchecked(uint32 a, uint32 b) external pure returns (uint32) { unchecked { return a - b; } }
    function sub32Checked(uint32 a, uint32 b) external pure returns (uint32) { return a - b; }

    function addIUnchecked(int256 a, int256 b) external pure returns (int256) { unchecked { return a + b; } }
    function addIChecked(int256 a, int256 b) external pure returns (int256) { return a + b; }
    function subIChecked(int256 a, int256 b) external pure returns (int256) { return a - b; }
    function mulIUnchecked(int256 a, int256 b) external pure returns (int256) { unchecked { return a * b; } }
    function mulIChecked(int256 a, int256 b) external pure returns (int256) { return a * b; }
    function addI8Checked(int8 a, int8 b) external pure returns (int8) { return a + b; }
    function mulI64Checked(int64 a, int64 b) external pure returns (int64) { return a * b; }
    function negUnchecked(int256 a) external pure returns (int256) { unchecked { return -a; } }
    function negChecked(int256 a) external pure returns (int256) { return -a; }
    function divIUnchecked(int256 a, int256 b) external pure returns (int256) { unchecked { return a / b; } }
    function divIChecked(int256 a, int256 b) external pure returns (int256) { return a / b; }
    function divUnchecked(uint256 a, uint256 b) external pure returns (uint256) { unchecked { return a / b; } }
    function powUnchecked(uint256 a, uint256 b) external pure returns (uint256) { unchecked { return a ** b; } }
    function powChecked(uint256 a, uint256 b) external pure returns (uint256) { return a ** b; }

    function storeUnchecked(uint256 x) external { unchecked { bal[msg.sender] = bal[msg.sender] * x + 1; } }
    function storeChecked(uint256 x) external { bal[msg.sender] = bal[msg.sender] * x + 1; }
    function smallUnchecked(uint8 x) external { unchecked { small += x; } }
    function smallChecked(uint8 x) external { small += x; }
    function signedUnchecked(int256 d) external { unchecked { signed += d; } }
    function signedChecked(int256 d) external { signed += d; }

    // Casts never revert.
    function truncKeep(uint256 x) external { total128 = uint128(x); last = x; }
    function truncOnly(uint256 x) external { t64 = uint64(x); }
    function truncAdd(uint256 x) external { total128 += uint128(x); }
    function truncReturn(uint256 x) external pure returns (uint8) { return uint8(x); }
    function realNarrow(uint128 x) external { total128 = x; }
    function intToUint(int256 x) external pure returns (uint256) { return uint256(x); }
    function redeem() external { bal[msg.sender] += uint256(signed); signed = 0; }
}
