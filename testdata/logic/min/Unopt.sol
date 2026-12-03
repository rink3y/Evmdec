// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Built with no optimizer, where a result
// starts as a zero on the stack and a helper that never changes it hands the zero back.
// build: no optimizer
pragma solidity 0.7.6;

contract Unopt {
    function nested(uint256 a, uint256 b) external pure returns (uint256 c) {
        require(a <= 8 && b <= 8, "too many");
        for (uint256 i = 0; i < a; i++) {
            for (uint256 j = 0; j < b; j++) {
                if ((i + j) % 3 == 0) c++;
            }
        }
    }
}
