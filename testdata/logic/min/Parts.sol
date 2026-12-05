// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A struct of fixed parts beside other
// arguments: left in the call data, copied to memory, and standing second. Its parts lie
// in the head of the call one after another, and what follows lies past them all.
pragma solidity 0.8.26;

contract Parts {
    struct Pair {
        uint64 amount;
        address owner;
    }

    uint256 public total;
    address public who;

    function left(Pair calldata p, uint8 k, uint256 n) external {
        total = p.amount + k + n;
        who = p.owner;
    }

    function copied(Pair memory p, uint256 n) external {
        total = p.amount + n;
        who = p.owner;
    }

    function second(uint256 n, Pair calldata p, bool on) external {
        if (on) {
            total = n + p.amount;
        }
    }
}
