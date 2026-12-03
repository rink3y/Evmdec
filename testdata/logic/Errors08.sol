// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. What only solc 0.8 has: custom errors, each
// built-in panic, try with typed catch clauses, value types and immutables.
pragma solidity >=0.8.13 <0.9.0;

type Price is uint128;

error Unauthorized(address who);
error TooLow(uint256 have, uint256 want);
error Empty();

interface IThing {
    function risky(uint256 x) external returns (uint256);
}

contract Errors08 {
    enum Mode { A, B, C }

    uint256[] public arr;
    Mode public mode;
    address public immutable deployer;
    uint256 public immutable fee;
    mapping(address => uint256) public bal;
    Price public price;
    uint256 public result;
    string public lastReason;
    bytes public lastRaw;
    uint256 public lastPanic;

    constructor(uint256 f) {
        deployer = msg.sender;
        fee = f;
    }

    function only() external {
        if (msg.sender != deployer) revert Unauthorized(msg.sender);
        result = 1;
    }

    function need(uint256 want) external {
        uint256 have = bal[msg.sender];
        if (have < want) revert TooLow(have, want);
        bal[msg.sender] = have - want;
    }

    function lastOf() external view returns (uint256) {
        if (arr.length == 0) revert Empty();
        return arr[arr.length - 1];
    }

    function at(uint256 i) external view returns (uint256) { return arr[i]; }
    function push(uint256 v) external { arr.push(v); }
    function popIt() external { arr.pop(); }
    function toMode(uint8 m) external { mode = Mode(m); }
    function divide(uint256 a, uint256 b) external pure returns (uint256) { return a / b; }
    function assertNotOne(uint256 x) external pure { assert(x != 1); }

    function alloc(uint256 n) external pure returns (uint256) {
        uint256[] memory x = new uint256[](n);
        return x.length;
    }

    function tryIt(IThing t, uint256 x) external {
        try t.risky(x) returns (uint256 r) {
            result = r;
        } catch Error(string memory reason) {
            lastReason = reason;
        } catch Panic(uint256 code) {
            lastPanic = code;
        } catch (bytes memory raw) {
            lastRaw = raw;
        }
    }

    function feePlus(uint256 x) external view returns (uint256) { return x + fee; }
    function setPrice(uint128 p) external { price = Price.wrap(p); }
    function priceTimes(uint128 n) external view returns (uint128) { return Price.unwrap(price) * n; }

    function limits() external pure returns (uint256, int256, uint64) {
        return (type(uint256).max, type(int256).min, type(uint64).max);
    }

    function chain() external view returns (uint256) { return block.chainid; }
    function joinBytes(bytes calldata a, bytes calldata b) external pure returns (bytes memory) { return bytes.concat(a, b); }
    function joinText(string calldata a, string calldata b) external pure returns (string memory) { return string.concat(a, b); }
    function tooHigh(uint256 a) external pure { if (a > 3) revert TooLow(a, 3); }

    function safe64(uint256 x) external pure returns (uint64) {
        if (x > type(uint64).max) revert TooLow(type(uint64).max, x);
        return uint64(x);
    }

    function tailSum(uint256[] calldata xs, uint256 from) external pure returns (uint256 s) {
        uint256[] calldata tail = xs[from:];
        for (uint256 i = 0; i < tail.length; i++) s += tail[i];
    }

    function balances() external view returns (uint256, uint256) {
        return (address(this).balance, block.basefee);
    }

    receive() external payable {
        bal[msg.sender] += msg.value;
    }

    fallback() external {
        revert Empty();
    }
}
