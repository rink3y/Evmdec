// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A value built in memory a word at a time
// and handed back whole, and one read back out of memory.
pragma solidity 0.7.6;

contract MemBuild {
    function encodeMove(address to, uint256 v) external pure returns (bytes memory) {
        return abi.encodeWithSelector(0xa9059cbb, to, v);
    }

    function decodeMove(bytes memory data) public pure returns (uint256 a, address b) {
        (a, b) = abi.decode(data, (uint256, address));
    }
}
