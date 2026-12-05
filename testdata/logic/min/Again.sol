// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A value stored under one key, another
// stored under a second, and the first stored again: with the two keys the same, the
// last store is the one that counts.
pragma solidity 0.8.26;

contract Again {
    mapping(uint256 => uint256) public held;

    function put(uint256 a, uint256 b, uint256 v) external {
        held[a] = v + 1;
        held[b] = 7;
        held[a] = v + 1;
    }
}
