// SPDX-License-Identifier: MIT
pragma solidity 0.8.26;
// build: no optimizer

// The selector of the call is kept in a slot beside other values, as the number its four
// bytes are, and a short number shares a slot with a flag.
contract Tag {
    uint64 public first;
    bytes4 public tag;
    uint8 public small;
    bool public flag;
    address public who;

    function mark(uint8 by) external {
        tag = msg.sig;
        small = small + by;
        flag = by > 3;
    }

    function clear() external {
        tag = bytes4(0);
        small = (small ^ small) >> (small % 8);
    }
}
