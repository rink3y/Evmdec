// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Checked sums of signed numbers revert where
// the signed result does not fit, which is not where a sum of words would.
pragma solidity 0.8.15;

contract SignedSumOld {
    uint8 public step;
    int256 public total;

    function addI(int256 a, int256 b) external pure returns (int256) { return a + b; }
    function subI(int256 a, int256 b) external pure returns (int256) { return a - b; }
    function mulI(int256 a, int256 b) external pure returns (int256) { return a * b; }
    function addI8(int8 a, int8 b) external pure returns (int8) { return a + b; }
    function subI8(int8 a, int8 b) external pure returns (int8) { return a - b; }
    function negI(int256 a) external pure returns (int256) { return -a; }
    function inc() external { step++; }
    function move(int256 d) external { total += d; }
}
