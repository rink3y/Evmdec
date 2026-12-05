// SPDX-License-Identifier: MIT
pragma solidity 0.8.19;

// Two steps of one statement fail in different ways. Which failure a caller sees is the
// one the code reaches first.
contract Order {
    uint128 public kept;
    uint128 public held;

    function both() external {
        kept = (held % held) & (held - type(uint128).max);
    }

    function grown(bytes32 key) external returns (bytes32) {
        count[key] += type(uint256).max;
        return key;
    }

    mapping(bytes32 => uint256) public count;
}
