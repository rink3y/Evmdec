// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Control flow: loops, early exits, ternaries,
// tests that stop short, modifiers and helpers with several results.
pragma solidity >=0.6.0 <0.9.0;

contract Flow {
    uint256[] public items;
    address public owner;
    uint256 public counter;
    bool private locked;

    modifier onlyOwner() {
        require(msg.sender == owner, "not owner");
        _;
    }

    modifier lock() {
        require(!locked, "locked");
        locked = true;
        _;
        locked = false;
    }

    modifier atLeast(uint256 v) {
        require(counter >= v, "too low");
        _;
    }

    function sumTo(uint256 n) external pure returns (uint256 s) {
        require(n <= 40, "too many");
        for (uint256 i = 1; i <= n; i++) s += i;
    }

    function firstAbove(uint256 limit) external view returns (uint256) {
        for (uint256 i = 0; i < items.length; i++) {
            if (items[i] > limit) return i;
        }
        return ~uint256(0);
    }

    function countEven(uint256 n) external pure returns (uint256 c) {
        require(n <= 40, "too many");
        for (uint256 i = 0; i < n; i++) {
            if (i % 2 == 1) continue;
            c++;
        }
    }

    function halvings(uint256 x) external pure returns (uint256 steps) {
        while (x > 1) {
            x /= 2;
            steps++;
        }
    }

    function thirds(uint256 x) external pure returns (uint256 n) {
        do {
            n++;
            x /= 3;
        } while (x != 0);
    }

    function nested(uint256 a, uint256 b) external pure returns (uint256 c) {
        require(a <= 8 && b <= 8, "too many");
        for (uint256 i = 0; i < a; i++) {
            for (uint256 j = 0; j < b; j++) {
                if ((i + j) % 3 == 0) c++;
            }
        }
    }

    function rootFloor(uint256 n) external pure returns (uint256 r) {
        require(n <= 2000, "too big");
        for (uint256 i = 0; i <= n; i++) {
            if (i * i > n) break;
            r = i;
        }
    }

    function ladder(uint256 x) external pure returns (uint256) {
        if (x < 10) return 1;
        else if (x < 100) return 2;
        else if (x < 1000) return 3;
        return 4;
    }

    function largest(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        return a > b ? (a > c ? a : c) : (b > c ? b : c);
    }

    function shortAnd(uint256 a, uint256 b) external pure returns (bool) {
        return a != 0 && 100 / a > b;
    }

    function shortOr(uint256 a, uint256 b) external pure returns (bool) {
        return a == 0 || b / a > 2;
    }

    function bump() internal returns (bool) {
        counter++;
        return true;
    }

    function effectAnd(uint256 a) external returns (bool) {
        return a > 5 && bump();
    }

    function effectOr(uint256 a) external returns (bool) {
        return a > 5 || bump();
    }

    function reset() external onlyOwner {
        counter = 0;
    }

    function guarded() external lock {
        counter += 1;
    }

    function take(uint256 v) external onlyOwner atLeast(v) {
        counter -= v;
    }

    function fact(uint256 n) internal pure returns (uint256) {
        return n <= 1 ? 1 : n * fact(n - 1);
    }

    function factorial(uint256 n) external pure returns (uint256) {
        require(n <= 20, "too big");
        return fact(n);
    }

    function fib(uint256 n) external pure returns (uint256 a) {
        require(n <= 60, "too big");
        uint256 b = 1;
        for (uint256 i = 0; i < n; i++) {
            (a, b) = (b, a + b);
        }
    }

    function gcd(uint256 a, uint256 b) external pure returns (uint256) {
        while (b != 0) {
            (a, b) = (b, a % b);
        }
        return a;
    }

    function find(uint256 x) external view returns (uint256) {
        uint256 lo = 0;
        uint256 hi = items.length;
        while (lo < hi) {
            uint256 mid = (lo + hi) / 2;
            if (items[mid] < x) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    function split(uint256 a) internal pure returns (uint256 q, uint256 r, bool big) {
        q = a / 10;
        r = a % 10;
        big = a > 1000;
    }

    function parts(uint256 a) external pure returns (uint256, uint256, bool) {
        return split(a);
    }

    function partsSum(uint256 a) external pure returns (uint256) {
        (uint256 q, uint256 r, bool big) = split(a);
        return big ? q + r : q * r;
    }

    function early(uint256 a) external {
        if (a == 0) return;
        counter = a;
        if (a > 100) return;
        counter = a * 2;
    }

    function removeAt(uint256 i) external {
        items[i] = items[items.length - 1];
        items.pop();
    }

    function pushMany(uint256 n, uint256 v) external {
        require(n <= 8, "too many");
        for (uint256 i = 0; i < n; i++) items.push(v + i);
    }

    function clearIfLong() external {
        if (items.length > 3) delete items;
    }

    function collatz(uint256 x) external pure returns (uint256 steps) {
        require(x > 0 && x < 100, "range");
        while (x != 1) {
            x = x % 2 == 0 ? x / 2 : 3 * x + 1;
            steps++;
        }
    }

    function classify(uint256 a, uint256 b, bool f) external pure returns (uint256) {
        if ((a > b && f) || (a == 0 && !f)) return 1;
        if (a == b) return 2;
        return 3;
    }
}
