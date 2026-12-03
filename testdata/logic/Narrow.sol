// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Arithmetic, casts and comparisons in types
// narrower than a word, and in signed types. The fields share storage slots on purpose.
pragma solidity >=0.6.0 <0.9.0;

contract Narrow {
    uint8 public u8;
    uint16 public u16;
    uint32 public u32;
    uint64 public u64;
    uint128 public u128;
    int8 public i8;
    int64 public i64;
    int128 public i128;
    int256 public i256;
    uint256 public acc;

    function add8(uint8 a, uint8 b) external pure returns (uint8) { return a + b; }
    function sub8(uint8 a, uint8 b) external pure returns (uint8) { return a - b; }
    function mul8(uint8 a, uint8 b) external pure returns (uint8) { return a * b; }
    function div8(uint8 a, uint8 b) external pure returns (uint8) { return a / b; }
    function add16(uint16 a, uint16 b) external pure returns (uint16) { return a + b; }
    function add64(uint64 a, uint64 b) external pure returns (uint64) { return a + b; }
    function sub64(uint64 a, uint64 b) external pure returns (uint64) { return a - b; }
    function mul64(uint64 a, uint64 b) external pure returns (uint64) { return a * b; }
    function add128(uint128 a, uint128 b) external pure returns (uint128) { return a + b; }
    function mul128(uint128 a, uint128 b) external pure returns (uint128) { return a * b; }

    function addStore8(uint8 x) external { u8 += x; }
    function addStore16(uint16 x) external { u16 += x; }
    function mulStore32(uint32 x) external { u32 *= x; }
    function addStore64(uint64 x) external { u64 += x; }
    function subStore128(uint128 x) external { u128 -= x; }
    function incStore8() external { u8++; }
    function decStore64() external { u64--; }

    function down8(uint256 x) external pure returns (uint8) { return uint8(x); }
    function down64(uint256 x) external pure returns (uint64) { return uint64(x); }
    function down128(uint256 x) external pure returns (uint128) { return uint128(x); }
    function downKeep(uint256 x) external { u128 = uint128(x); acc = x; }
    function downOnly(uint256 x) external { u64 = uint64(x); }
    function up(uint8 x) external pure returns (uint256) { return x; }
    function mixed(uint8 a, uint256 b) external pure returns (uint256) { return a + b; }
    function scale(uint8 a) external pure returns (uint16) { return uint16(a) * 300; }
    function widenThenMul(uint64 a, uint64 b) external pure returns (uint256) { return uint256(a) * b; }
    function mulThenWiden(uint64 a, uint64 b) external pure returns (uint256) { return a * b; }

    function addI8(int8 a, int8 b) external pure returns (int8) { return a + b; }
    function subI8(int8 a, int8 b) external pure returns (int8) { return a - b; }
    function mulI64(int64 a, int64 b) external pure returns (int64) { return a * b; }
    function divI64(int64 a, int64 b) external pure returns (int64) { return a / b; }
    function modI64(int64 a, int64 b) external pure returns (int64) { return a % b; }
    function addI256(int256 a, int256 b) external pure returns (int256) { return a + b; }
    function subI256(int256 a, int256 b) external pure returns (int256) { return a - b; }
    function mulI256(int256 a, int256 b) external pure returns (int256) { return a * b; }
    function divI256(int256 a, int256 b) external pure returns (int256) { return a / b; }
    function modI256(int256 a, int256 b) external pure returns (int256) { return a % b; }
    function negI256(int256 a) external pure returns (int256) { return -a; }
    function negI8(int8 a) external pure returns (int8) { return -a; }
    function absI(int256 a) external pure returns (uint256) { return a >= 0 ? uint256(a) : uint256(-a); }

    function toUint(int256 a) external pure returns (uint256) { return uint256(a); }
    function toInt(uint256 a) external pure returns (int256) { return int256(a); }
    function widenI(int8 a) external pure returns (int256) { return a; }
    function narrowI(int256 a) external pure returns (int8) { return int8(a); }
    function i8ToU8(int8 a) external pure returns (uint8) { return uint8(a); }
    function u8ToI8(uint8 a) external pure returns (int8) { return int8(a); }

    function storeI8(int8 x) external { i8 = x; }
    function addStoreI64(int64 x) external { i64 += x; }
    function subStoreI128(int128 x) external { i128 -= x; }
    function addStoreI256(int256 x) external { i256 += x; }
    function i8Plus(int256 x) external view returns (int256) { return x + i8; }

    function ltI(int256 a, int256 b) external pure returns (bool) { return a < b; }
    function gtI8(int8 a, int8 b) external pure returns (bool) { return a > b; }
    function isNeg(int256 a) external pure returns (bool) { return a < 0; }
    function lt8(uint8 a, uint8 b) external pure returns (bool) { return a < b; }

    function sar(int256 a, uint256 n) external pure returns (int256) { return a >> n; }
    function sarI8(int8 a, uint8 n) external pure returns (int8) { return a >> n; }
    function shl8(uint8 a, uint8 n) external pure returns (uint8) { return a << n; }
    function shr64(uint64 a, uint256 n) external pure returns (uint64) { return a >> n; }

    function stamp32() external { u32 = uint32(block.timestamp); }
    function elapsed32() external view returns (uint32) { return uint32(block.timestamp) - u32; }
    function signedDelta(int256 d) external {
        if (d < 0) acc -= uint256(-d);
        else acc += uint256(d);
    }
}
