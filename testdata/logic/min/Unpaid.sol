// SPDX-License-Identifier: MIT
pragma solidity 0.8.26;

// A function that takes no ether still reads how much was sent, through a helper it
// shares with one that does.
contract Unpaid {
    uint256 public last;
    mapping(address => uint256) public given;

    function seen(uint256 more) internal returns (uint256) {
        given[msg.sender] += msg.value;
        return msg.value + more;
    }

    function note(uint256 more) external {
        last = seen(more);
    }

    function pay(uint256 more) external payable {
        last = seen(more) * 2;
    }
}
