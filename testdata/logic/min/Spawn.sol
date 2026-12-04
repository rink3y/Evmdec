// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A contract made from code the maker
// carries in its own code, with a value put after it, at an address worked out and at
// one the caller picks.
pragma solidity 0.8.26;

contract Kid {
    address public maker;
    uint256 public tag;

    constructor(uint256 t) payable {
        maker = msg.sender;
        tag = t;
    }
}

contract Spawn {
    address public last;

    function make(uint256 tag) external returns (address) {
        Kid kid = new Kid(tag);
        last = address(kid);
        return address(kid);
    }

    function makeAt(uint256 tag, bytes32 salt) external payable {
        Kid kid = new Kid{salt: salt, value: msg.value}(tag);
        last = address(kid);
    }
}
