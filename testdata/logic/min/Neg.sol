// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. The negative of a signed number fails only
// for the smallest one, where the difference of two words from nothing fails for all.
pragma solidity 0.8.4;

contract Neg {
    uint256 public acc;

    function neg(int256 a) external pure returns (int256) { return -a; }
    function neg8(int8 a) external pure returns (int8) { return -a; }
    function abs(int256 a) external pure returns (uint256) { return a >= 0 ? uint256(a) : uint256(-a); }
    function move(int256 d) external {
        if (d < 0) acc -= uint256(-d);
        else acc += uint256(d);
    }
}
