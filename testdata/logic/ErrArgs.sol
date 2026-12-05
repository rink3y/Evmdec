// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Errors that carry what went wrong: numbers,
// an account, text and bytes, raised from a function, a helper and a loop.
pragma solidity >=0.8.13 <0.9.0;

contract ErrArgs {
    error TooSmall(uint256 given, uint256 least);
    error NotOwner(address caller, address owner);
    error Named(string what);
    error Raw(bytes data, uint8 kind);
    error Empty();
    error Mixed(address who, uint64 when, bool late, bytes32 tag);

    address public owner;
    uint256 public least;
    uint256 public sum;

    function claim() external { if (owner != address(0)) revert NotOwner(msg.sender, owner); owner = msg.sender; }
    function setLeast(uint256 l) external { if (msg.sender != owner) revert NotOwner(msg.sender, owner); least = l; }
    function give(uint256 x) external { if (x < least) revert TooSmall(x, least); sum += x; }
    function named(uint256 x) external pure { if (x == 1) revert Named("one"); if (x == 2) revert Named("a text that is longer than thirty-two bytes of data"); }
    function raw(bytes calldata data) external pure { if (data.length > 4) revert Raw(data, uint8(data.length)); }
    function empty(uint256 x) external pure { if (x == 0) revert Empty(); }
    function mixed(uint64 when, bytes32 tag) external view { if (when < block.timestamp) revert Mixed(msg.sender, when, true, tag); }
    function check(uint256 x) internal view { if (x < least) revert TooSmall(x, least); }
    function giveAll(uint256[] calldata xs) external {
        for (uint256 i = 0; i < xs.length; i++) {
            check(xs[i]);
            sum += xs[i];
        }
    }
    function requireNamed(uint256 x) external pure { require(x != 5, "five"); if (x == 6) revert Named("six"); }
}
