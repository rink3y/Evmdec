// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. An unchecked result used by a checked
// operation wraps where it is worked out, and only the operation that uses it reverts.
pragma solidity 0.8.26;

contract Wrap {
    mapping(address => uint256) public bal;
    uint256 public total;

    function mulThenSub(uint256 n, uint256 each) external {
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

    function addThenAdd(uint256 a, uint256 b) external view returns (uint256) {
        uint256 s;
        unchecked { s = a + b; }
        return s + total;
    }

    function mulThenAdd(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        uint256 p;
        unchecked { p = a * b; }
        return p + c;
    }

    function pow(uint256 a, uint256 b) external pure returns (uint256) { unchecked { return a ** b; } }
    function tenTo(uint256 e) external pure returns (uint256) { return 10 ** e; }
    function tenToWraps(uint256 e) external pure returns (uint256) { unchecked { return 10 ** e; } }
}
