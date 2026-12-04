// SPDX-License-Identifier: MIT
pragma solidity 0.7.6;

// A value is stored and then used as a key. The key is the value the slot now holds,
// not the one it held when the value was worked out.
contract Reread {
    uint256 public last;
    mapping(uint256 => uint256) public seen;

    function hashed() external {
        last = uint256(keccak256(abi.encode(last, address(1))));
        seen[last] = 2;
    }

    function added(uint256 more) external {
        last = last + more;
        seen[last] = 2;
    }
}
