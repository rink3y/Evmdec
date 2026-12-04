// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A struct left in the call data, each part
// held to its type only where it is first read, after the function may have failed for
// something else.
pragma solidity 0.8.26;

contract Lazy {
    struct Order {
        address maker;
        uint256 amount;
        uint64 expiry;
        bool buy;
    }

    Order public last;
    uint256 public total;

    function submit(Order calldata o) external {
        require(o.expiry > block.timestamp, "expired");
        require(o.maker == msg.sender, "maker");
        last = Order(o.maker, o.amount, o.expiry, o.buy);
        total += o.amount;
    }
}
