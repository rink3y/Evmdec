// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Tests and what they guard: the order they
// run in, the edge between < and <=, who may call, when, and what is logged.
pragma solidity >=0.6.0 <0.9.0;

contract Guard {
    address public owner;
    address public pending;
    bool public paused;
    uint256 public start;
    uint256 public end;
    uint256 public cap;
    uint256 public raised;
    mapping(address => uint8) public role;
    mapping(address => uint256) public contributed;
    uint256 public nonce;

    event Raised(address indexed who, uint256 amount, uint256 total);
    event Note(string text, bytes data);
    event Anon(uint256 indexed a, uint256 b) anonymous;
    event Three(address indexed a, address indexed b, uint256 indexed c, uint256 d);

    function plain(uint256 x) external { require(x > 10); nonce = x; }
    function withText(uint256 x) external { require(x > 10, "too small"); nonce = x; }
    function longText(uint256 x) external { require(x != 0, "this reason is deliberately longer than thirty-two bytes"); nonce = x; }
    function revertIf(uint256 x) external { if (x == 7) revert("seven"); nonce = x; }
    function bareRevert(uint256 x) external { if (x == 7) revert(); nonce = x; }
    function assertIt(uint256 x) external { assert(x != 3); nonce = x; }

    function inOrder(uint256 a, uint256 b) external {
        require(a > 1, "A");
        require(b > 2, "B");
        require(a < b, "C");
        nonce = a + b;
    }

    function lt(uint256 a, uint256 b) external pure returns (bool) { return a < b; }
    function le(uint256 a, uint256 b) external pure returns (bool) { return a <= b; }
    function gt(uint256 a, uint256 b) external pure returns (bool) { return a > b; }
    function ge(uint256 a, uint256 b) external pure returns (bool) { return a >= b; }
    function eq(uint256 a, uint256 b) external pure returns (bool) { return a == b; }
    function ne(uint256 a, uint256 b) external pure returns (bool) { return a != b; }
    function slt(int256 a, int256 b) external pure returns (bool) { return a < b; }
    function sle(int256 a, int256 b) external pure returns (bool) { return a <= b; }
    function sge(int256 a, int256 b) external pure returns (bool) { return a >= b; }
    function between(uint256 x, uint256 lo, uint256 hi) external pure returns (bool) { return lo <= x && x <= hi; }
    function underCap(uint256 i) external view returns (bool) { return i < cap; }
    function upToCap(uint256 i) external view returns (bool) { return i <= cap; }

    function open() external view returns (bool) {
        return block.timestamp >= start && block.timestamp < end;
    }

    function contribute() external payable {
        require(!paused, "paused");
        require(block.timestamp >= start && block.timestamp <= end, "closed");
        require(raised + msg.value <= cap, "cap");
        raised += msg.value;
        contributed[msg.sender] += msg.value;
        emit Raised(msg.sender, msg.value, raised);
    }

    function setCap(uint256 c) external {
        require(msg.sender == owner, "not owner");
        cap = c;
    }

    // BUG: tx.origin where msg.sender is meant.
    function pause() external {
        require(tx.origin == owner, "not owner");
        paused = true;
    }

    function rankAtLeast(uint8 r) external view returns (bool) { return role[msg.sender] >= r; }

    function grant(address who, uint8 r) external {
        require(role[msg.sender] > r, "rank");
        role[who] = r;
    }

    function propose(address p) external {
        require(msg.sender == owner, "not owner");
        pending = p;
    }

    function accept() external {
        require(msg.sender == pending, "not pending");
        owner = pending;
        pending = address(0);
    }

    function setWindow(uint256 s, uint256 e) external {
        require(msg.sender == owner, "not owner");
        require(s < e, "order");
        start = s;
        end = e;
    }

    function setPending(address a) external {
        require(a != address(0), "zero");
        pending = a;
    }

    function useNonce(uint256 n) external {
        require(n == nonce, "nonce");
        nonce++;
    }

    function note(string calldata t, bytes calldata d) external { emit Note(t, d); }
    function anon(uint256 a, uint256 b) external { emit Anon(a, b); }
    function three(address b, uint256 c, uint256 d) external { emit Three(msg.sender, b, c, d); }

    function blockData() external view returns (uint256, uint256, address) {
        return (block.number, block.timestamp, block.coinbase);
    }

    function isEoa() external view returns (bool) { return msg.sender == tx.origin; }
    function payExact() external payable { require(msg.value == 1 ether, "price"); nonce++; }
    function free() external { nonce++; }
    function hashOf(uint256 n) external view returns (bytes32) { return blockhash(n); }
}
