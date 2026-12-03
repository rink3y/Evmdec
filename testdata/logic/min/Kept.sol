// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A slot one function writes a flag to and
// another a whole word, a mapping keyed by a number that was shifted, and an unsigned
// argument that is read as a signed one.
pragma solidity 0.8.26;

interface IFeed {
    function latest() external view returns (uint256);
}

contract Kept {
    uint256 public price;
    mapping(uint256 => uint256) public bitmap;
    IFeed public feed;

    function refresh() external { price = feed.latest(); }
    function ping(address target) external {
        (bool ok, ) = target.call{gas: 5000}("");
        price = ok ? 1 : 0;
    }
    function set(uint256 i) external { bitmap[i >> 8] |= uint256(1) << (i & 0xff); }
    function test(uint256 i) external view returns (bool) { return bitmap[i >> 8] & (uint256(1) << (i & 0xff)) != 0; }
    function signed(uint8 a) external pure returns (int8) { return int8(a); }
    // A flag moved up a word: a choice of 1 or 0 is eight bits wide where it is written.
    function flagBit(bool a) external pure returns (uint256) { return uint256(a ? 1 : 0) << 24; }
    function flagTimes(bool a) external pure returns (uint256) { return uint256(a ? 1 : 0) * 1000; }
}
