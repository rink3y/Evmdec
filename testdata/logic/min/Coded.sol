// SPDX-License-Identifier: MIT
pragma solidity 0.8.26;

// One function takes a struct with a list in it, which the text has no header for, beside
// one that is plain.
contract Coded {
    struct Batch {
        uint256 scale;
        uint256[] amounts;
    }

    uint256 public total;

    function add(Batch calldata b) external {
        for (uint256 i = 0; i < b.amounts.length; i++) total += b.amounts[i] * b.scale;
    }

    function plain(uint256 x) external {
        total += x;
    }
}
