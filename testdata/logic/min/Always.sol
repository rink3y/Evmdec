// SPDX-License-Identifier: MIT
pragma solidity 0.8.26;
// build: no optimizer

// A sum of two written numbers that cannot fit fails when it is reached, with the
// failure of the sum, before anything after it is looked at.
contract Always {
    uint256 public last;

    function never() external returns (uint256) {
        require((uint64(7) - uint64(10)) == (uint64(2) / uint64(7)));
        last = 3;
        return 1;
    }

    function sometimes(uint64 from) external returns (uint256) {
        require((from - uint64(10)) == 3);
        last = 4;
        return 1;
    }
}
