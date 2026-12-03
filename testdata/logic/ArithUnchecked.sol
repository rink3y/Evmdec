// SPDX-License-Identifier: MIT
// DELIBERATELY VULNERABLE. A decompiler fixture, never to be deployed.
//
// Built with solc 0.8, where arithmetic is checked unless the author opts out. These are the
// places the article says overflow still hides in current code: `unchecked` blocks, narrowing
// casts, signed arithmetic and assembly. Each bug has a checked twin beside it, so a reader of
// the decompiled text can be asked the one question that matters: which of the two wraps?
pragma solidity >=0.8.0 <0.9.0;

contract ArithUnchecked {
    mapping(address => uint256) public balances;
    mapping(address => uint64) public unlockAt;
    uint128 public totalDeposits;
    uint8 public level;
    int256 public score;

    // --- addition ---------------------------------------------------------------------
    // BUG: wraps.
    function addUnchecked(uint256 _amount) external {
        unchecked {
            balances[msg.sender] += _amount;
        }
    }

    // Safe twin: Panic(0x11) on overflow.
    function addChecked(uint256 _amount) external {
        balances[msg.sender] += _amount;
    }

    // --- subtraction ------------------------------------------------------------------
    // BUG: no balance test and no check. 0 - 1 is 2^256 - 1.
    function subUnchecked(address _to, uint256 _amount) external {
        unchecked {
            balances[msg.sender] -= _amount;
            balances[_to] += _amount;
        }
    }

    // Safe twin.
    function subChecked(address _to, uint256 _amount) external {
        balances[msg.sender] -= _amount;
        balances[_to] += _amount;
    }

    // --- multiplication ---------------------------------------------------------------
    // BUG: the BatchOverflow shape in 0.8 clothes.
    function batchUnchecked(address[] calldata _to, uint256 _each) external {
        uint256 total;
        unchecked {
            total = _to.length * _each;
        }
        require(balances[msg.sender] >= total, "insufficient");
        balances[msg.sender] -= total;
        for (uint256 i = 0; i < _to.length; ++i) {
            balances[_to[i]] += _each;
        }
    }

    // Safe twin.
    function batchChecked(address[] calldata _to, uint256 _each) external {
        uint256 total = _to.length * _each;
        require(balances[msg.sender] >= total, "insufficient");
        balances[msg.sender] -= total;
        for (uint256 i = 0; i < _to.length; ++i) {
            balances[_to[i]] += _each;
        }
    }

    // --- narrowing casts --------------------------------------------------------------
    // BUG: a cast never reverts, checked arithmetic or not. 2^128 becomes 0.
    function depositTruncated(uint256 _amount) external {
        totalDeposits += uint128(_amount);
        balances[msg.sender] += _amount;
    }

    // BUG: the lock end is cut to 64 bits, so a long enough duration unlocks at once.
    function lock(uint256 _duration) external {
        unlockAt[msg.sender] = uint64(block.timestamp + _duration);
    }

    // BUG: uint8 arithmetic in an unchecked block. 255 + 1 is 0.
    function levelUp(uint8 _by) external {
        unchecked {
            level += _by;
        }
    }

    // Safe twin.
    function levelUpChecked(uint8 _by) external {
        level += _by;
    }

    // --- signed arithmetic ------------------------------------------------------------
    // BUG: int256 max + 1 is int256 min; and a negative delta is a subtraction in disguise.
    function adjustScore(int256 _delta) external {
        unchecked {
            score += _delta;
        }
    }

    // BUG: a negative number cast to uint is enormous.
    function redeemScore() external {
        balances[msg.sender] += uint256(score);
        score = 0;
    }

    // --- assembly ---------------------------------------------------------------------
    // BUG: Yul arithmetic is never checked.
    function mulAssembly(uint256 _a, uint256 _b) external pure returns (uint256 r) {
        assembly {
            r := mul(_a, _b)
        }
    }

    // Safe twin.
    function mulChecked(uint256 _a, uint256 _b) external pure returns (uint256) {
        return _a * _b;
    }
}
