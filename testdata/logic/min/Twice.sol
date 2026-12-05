// SPDX-License-Identifier: MIT
pragma solidity 0.8.4;

// A helper stores twice and gives back a number worked out from what it read between
// the two stores, which its caller cannot read before the call or after it.
contract Twice {
    uint256 public first;
    uint8 public small;
    uint256 public other;

    event Seen(int256 a);

    function stepped(uint128 a, int256 b, uint32 c) external returns (uint64) {
        emit Seen(b);
        first = other;
        small = small - (uint8(254) >> (small % 8));
        return (uint64(7) ^ uint64(3)) << (small % 8);
    }

    function same(uint8 to, uint256 key) external payable {
        small = to;
        count[bytes32(key)] += 2;
        wide += (far + wide) * (int64(2) | wide);
        small = small;
    }

    int64 public wide;
    int64 public far;
    mapping(bytes32 => uint64) public count;
}
