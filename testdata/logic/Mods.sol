// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Modifiers: one with an argument, two on one
// function, one that runs code after the body, and one that changes what is given back.
pragma solidity >=0.6.0 <0.9.0;

contract Mods {
    address public owner;
    uint256 public depth;
    uint256 public count;
    uint256 public floor;
    bool public locked;
    mapping(address => uint256) public level;

    modifier onlyOwner() {
        require(msg.sender == owner, "owner");
        _;
    }

    modifier atLeast(uint256 wanted) {
        require(level[msg.sender] >= wanted, "level");
        _;
    }

    modifier counted() {
        _;
        count += 1;
    }

    modifier nonReentrant() {
        require(!locked, "locked");
        locked = true;
        _;
        locked = false;
    }

    modifier above(uint256 x) {
        if (x > floor) {
            _;
        }
    }

    function claim() external { require(owner == address(0)); owner = msg.sender; }
    function setFloor(uint256 f) external onlyOwner { floor = f; }
    function grant(address who, uint256 l) external onlyOwner counted { level[who] = l; }
    function deep(uint256 d) external atLeast(2) counted { depth = d; }
    function both(uint256 d) external onlyOwner atLeast(1) { depth = d + 1; }
    function guarded(uint256 d) external nonReentrant returns (uint256) { depth = d; return d * 2; }
    function maybe(uint256 x) external above(x) returns (uint256) { depth = x; return x; }
    function early(uint256 x) external counted returns (uint256) {
        if (x == 0) return 7;
        depth = x;
        return x;
    }
}
