// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A checked sum or product of narrow numbers
// reverts at the limit of the narrow type, not of the word.
pragma solidity 0.8.26;

contract NarrowSum {
    uint8 public level;

    function add8(uint8 a, uint8 b) external pure returns (uint8) { return a + b; }
    function mul64(uint64 a, uint64 b) external pure returns (uint64) { return a * b; }
    function add128(uint128 a, uint128 b) external pure returns (uint128) { return a + b; }
    function scale(uint8 a) external pure returns (uint16) { return uint16(a) * 300; }
    function widen(uint64 a, uint64 b) external pure returns (uint256) { return a * b; }
    function up(uint8 by) external { level += by; }
}
