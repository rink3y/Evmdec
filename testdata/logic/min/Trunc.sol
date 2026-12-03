// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A cast cuts a word and never reverts, so an
// argument that is cast is still a whole word.
pragma solidity 0.8.26;

contract Trunc {
    uint128 public low;
    uint256 public last;

    function keep(uint256 x) external { low = uint128(x); last = x; }
    function only(uint256 x) external { low = uint128(x); }
    function back(uint256 x) external pure returns (uint8) { return uint8(x); }
    function real(uint128 x) external { low = x; }
}
