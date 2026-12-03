// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Bitwise operations, shifts, bitmaps, values
// packed into a word by hand and conversions between addresses, numbers and byte strings.
pragma solidity >=0.6.0 <0.9.0;

contract Bits {
    mapping(uint256 => uint256) public bitmap;
    uint256 public pair;
    uint256 public flags;

    function and2(uint256 a, uint256 b) external pure returns (uint256) { return a & b; }
    function or2(uint256 a, uint256 b) external pure returns (uint256) { return a | b; }
    function xor2(uint256 a, uint256 b) external pure returns (uint256) { return a ^ b; }
    function not1(uint256 a) external pure returns (uint256) { return ~a; }
    function shl(uint256 a, uint256 n) external pure returns (uint256) { return a << n; }
    function shr(uint256 a, uint256 n) external pure returns (uint256) { return a >> n; }
    function shl3(uint256 a) external pure returns (uint256) { return a << 3; }
    function shr128(uint256 a) external pure returns (uint256) { return a >> 128; }
    function sarNeg(int256 a, uint256 n) external pure returns (int256) { return a >> n; }
    function halfNeg(int256 a) external pure returns (int256) { return a / 2; }
    // Before 0.7 the literal is a uint8, so the result is cut to eight bits.
    function oneShl(uint256 n) external pure returns (uint256) { return 1 << n; }

    function setBit(uint256 i) external { bitmap[i >> 8] |= uint256(1) << (i & 0xff); }
    function clearBit(uint256 i) external { bitmap[i >> 8] &= ~(uint256(1) << (i & 0xff)); }
    function testBit(uint256 i) external view returns (bool) { return bitmap[i >> 8] & (uint256(1) << (i & 0xff)) != 0; }
    function toggleFlag(uint8 n) external { flags ^= uint256(1) << n; }
    function hasAll(uint256 mask) external view returns (bool) { return flags & mask == mask; }
    function hasAny(uint256 mask) external view returns (bool) { return flags & mask != 0; }

    function pack(uint128 hi, uint128 lo) external { pair = (uint256(hi) << 128) | lo; }
    function high() external view returns (uint128) { return uint128(pair >> 128); }
    function low() external view returns (uint128) { return uint128(pair); }
    function packThree(uint64 a, uint64 b, uint128 c) external pure returns (uint256) { return (uint256(a) << 192) | (uint256(b) << 128) | c; }

    function addrToUint(address a) external pure returns (uint256) { return uint256(uint160(a)); }
    function uintToAddr(uint256 x) external pure returns (address) { return address(uint160(x)); }
    function addrToBytes(address a) external pure returns (bytes20) { return bytes20(a); }
    function wordToAddr(bytes32 b) external pure returns (address) { return address(uint160(uint256(b))); }
    function firstByte(bytes32 b) external pure returns (bytes1) { return b[0]; }
    function byteN(bytes32 b, uint256 i) external pure returns (bytes1) { return b[i]; }
    function fourToUint(bytes4 b) external pure returns (uint32) { return uint32(b); }
    function uintToFour(uint32 x) external pure returns (bytes4) { return bytes4(x); }
    function wordShl(bytes32 b, uint256 n) external pure returns (bytes32) { return b << n; }
    function wordShr(bytes32 b, uint256 n) external pure returns (bytes32) { return b >> n; }
    function cutWord(bytes32 b) external pure returns (bytes8) { return bytes8(b); }
    function padFour(bytes4 b) external pure returns (bytes32) { return bytes32(b); }

    function rotl(uint256 x, uint256 n) external pure returns (uint256) { return (x << n) | (x >> (256 - n)); }
    function lowestBit(uint256 x) external pure returns (uint256) { return x & (~x + 1); }
    function isPow2(uint256 x) external pure returns (bool) { return x != 0 && (x & (x - 1)) == 0; }
    function maskLow(uint256 x, uint256 bits) external pure returns (uint256) { return x & ((uint256(1) << bits) - 1); }
    function topBit(int256 x) external pure returns (bool) { return uint256(x) >> 255 == 1; }
    function swap16(uint16 x) external pure returns (uint16) { return (x >> 8) | (x << 8); }
    function xorSwap(uint256 a, uint256 b) external pure returns (uint256, uint256) {
        a ^= b;
        b ^= a;
        a ^= b;
        return (a, b);
    }

    function popcount(uint256 x) external pure returns (uint256 c) {
        while (x != 0) {
            x &= x - 1;
            c++;
        }
    }
}
