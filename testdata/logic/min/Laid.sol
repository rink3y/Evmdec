// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Values built in memory by code that knows
// where free memory starts and names every place in it by number.
// build: through IR
pragma solidity 0.8.26;

contract Laid {
    function squares(uint256 n) external pure returns (uint256[] memory out) {
        require(n <= 16, "too many");
        out = new uint256[](n);
        for (uint256 i = 0; i < n; i++) out[i] = i * i;
    }

    function join(string calldata a, string calldata b) external pure returns (string memory) {
        return string.concat(a, b);
    }
}
