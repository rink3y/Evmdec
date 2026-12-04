// SPDX-License-Identifier: MIT
pragma solidity 0.8.26;

// A list taken into memory. A call that names more items than memory can hold fails
// with a panic, before the decoder asks whether the items are all in the call.
contract MemList {
    function sum(uint256[] memory xs) public pure returns (uint256 s) {
        for (uint256 i = 0; i < xs.length; i++) s += xs[i];
    }
}
