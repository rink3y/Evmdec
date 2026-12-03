// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Whole-word arithmetic, one operation to a
// function. Before 0.8 every one of these wraps and from 0.8 every one is checked.
pragma solidity >=0.6.0 <0.9.0;

contract Arith256 {
    uint256 public acc;
    mapping(address => uint256) public bal;

    function add(uint256 a, uint256 b) external pure returns (uint256) { return a + b; }
    function sub(uint256 a, uint256 b) external pure returns (uint256) { return a - b; }
    function mul(uint256 a, uint256 b) external pure returns (uint256) { return a * b; }
    function div(uint256 a, uint256 b) external pure returns (uint256) { return a / b; }
    function mod(uint256 a, uint256 b) external pure returns (uint256) { return a % b; }
    function pow(uint256 a, uint256 b) external pure returns (uint256) { return a ** b; }
    function addm(uint256 a, uint256 b, uint256 m) external pure returns (uint256) { return addmod(a, b, m); }
    function mulm(uint256 a, uint256 b, uint256 m) external pure returns (uint256) { return mulmod(a, b, m); }

    function mulDiv(uint256 a, uint256 b, uint256 c) external pure returns (uint256) { return a * b / c; }
    function divMul(uint256 a, uint256 b, uint256 c) external pure returns (uint256) { return a / c * b; }
    function addMulDiv(uint256 a, uint256 b, uint256 c, uint256 d) external pure returns (uint256) { return (a + b) * c / d; }
    function sumOfProducts(uint256 a, uint256 b, uint256 c, uint256 d) external pure returns (uint256) { return a * b + c * d; }
    function percent(uint256 amount, uint256 bps) external pure returns (uint256) { return amount * bps / 10000; }
    function avg(uint256 a, uint256 b) external pure returns (uint256) { return (a + b) / 2; }
    function avgSafe(uint256 a, uint256 b) external pure returns (uint256) { return (a & b) + (a ^ b) / 2; }
    function square(uint256 a) external pure returns (uint256) { return a * a; }
    function cube(uint256 a) external pure returns (uint256) { return a * a * a; }

    function constAdd(uint256 a) external pure returns (uint256) { return a + 1; }
    function constSub(uint256 a) external pure returns (uint256) { return a - 1; }
    function constMul(uint256 a) external pure returns (uint256) { return a * 1000; }
    function mulPow2(uint256 a) external pure returns (uint256) { return a * 8; }
    function divConst(uint256 a) external pure returns (uint256) { return a / 3; }
    function divPow2(uint256 a) external pure returns (uint256) { return a / 16; }
    function modConst(uint256 a) external pure returns (uint256) { return a % 7; }
    function modPow2(uint256 a) external pure returns (uint256) { return a % 32; }
    function tenTo(uint256 e) external pure returns (uint256) { return 10 ** e; }
    function twoTo(uint256 e) external pure returns (uint256) { return 2 ** e; }

    function diffAbs(uint256 a, uint256 b) external pure returns (uint256) { return a > b ? a - b : b - a; }
    function min(uint256 a, uint256 b) external pure returns (uint256) { return a < b ? a : b; }
    function max(uint256 a, uint256 b) external pure returns (uint256) { return a > b ? a : b; }
    function subOrZero(uint256 a, uint256 b) external pure returns (uint256) { return a > b ? a - b : 0; }

    function incAcc() external { acc++; }
    function decAcc() external { acc--; }
    function addAcc(uint256 x) external { acc += x; }
    function subAcc(uint256 x) external { acc -= x; }
    function mulAcc(uint256 x) external { acc *= x; }
    function divAcc(uint256 x) external { acc /= x; }
    function preInc() external returns (uint256) { return ++acc; }
    function postInc() external returns (uint256) { return acc++; }

    function transfer(address to, uint256 v) external {
        require(bal[msg.sender] >= v, "insufficient");
        bal[msg.sender] -= v;
        bal[to] += v;
    }

    function transferNoTest(address to, uint256 v) external {
        bal[msg.sender] -= v;
        bal[to] += v;
    }

    function fee(uint256 amount) external view returns (uint256 net, uint256 cut) {
        cut = amount * acc / 1e18;
        net = amount - cut;
    }
}
