// SPDX-License-Identifier: MIT
// DELIBERATELY VULNERABLE. A decompiler fixture, never to be deployed.
//
// Built with solc before 0.8, where + - * wrap silently. Every function below is one of the
// arithmetic bugs described at
// https://smartcontractshacking.com/attacks/arithmetic-overflows-underflows
pragma solidity >=0.6.2 <0.8.0;

contract ArithLegacy {
    mapping(address => uint256) public balances;
    mapping(address => uint256) public lockTime;
    mapping(address => uint256) public staked;
    mapping(address => uint256) public stakedAt;
    uint256 public totalSupply;
    uint256 public pricePerToken = 1 ether;
    uint256 public rewardRate = 3;
    uint256 public freeSlots;
    address public owner;

    event Transfer(address indexed from, address indexed to, uint256 value);

    // --- 1. Integer overflow (addition): the time lock ------------------------------------
    function deposit() external payable {
        balances[msg.sender] += msg.value;
        lockTime[msg.sender] = block.timestamp + 1 weeks;
    }

    // BUG: lockTime + _seconds wraps past 2^256 to a time in the past.
    function increaseLockTime(uint256 _seconds) external {
        lockTime[msg.sender] += _seconds;
    }

    function withdraw() external {
        uint256 amount = balances[msg.sender];
        require(amount > 0, "nothing to withdraw");
        require(block.timestamp > lockTime[msg.sender], "locked");
        balances[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        require(ok, "send failed");
    }

    // --- 2. Integer underflow (subtraction) -----------------------------------------------
    // BUG: for a uint the difference is never below zero, so the test always passes and
    // the sender's balance wraps to nearly 2^256.
    function transfer(address _to, uint256 _value) external returns (bool) {
        require(balances[msg.sender] - _value >= 0, "insufficient");
        balances[msg.sender] -= _value;
        balances[_to] += _value;
        emit Transfer(msg.sender, _to, _value);
        return true;
    }

    // BUG: a counter taken below zero. From 0 it becomes 2^256 - 1 and the gate opens.
    function releaseSlot() external {
        freeSlots -= 1;
    }

    function claimOwnership() external {
        require(freeSlots > 100, "no free slot");
        owner = msg.sender;
    }

    // --- 3. Multiplication overflow -------------------------------------------------------
    // BUG (BatchOverflow, BEC token 2018): cnt * _value wraps to 0 for 2 receivers and
    // _value = 2^255, the balance test passes and each receiver is credited 2^255.
    function batchTransfer(address[] calldata _receivers, uint256 _value) external returns (bool) {
        uint256 cnt = _receivers.length;
        uint256 amount = cnt * _value;
        require(cnt > 0 && cnt <= 20, "bad count");
        require(_value > 0 && balances[msg.sender] >= amount, "insufficient");
        balances[msg.sender] -= amount;
        for (uint256 i = 0; i < cnt; i++) {
            balances[_receivers[i]] += _value;
            emit Transfer(msg.sender, _receivers[i], _value);
        }
        return true;
    }

    // BUG: _amount * pricePerToken wraps, so a huge amount costs almost nothing.
    function buy(uint256 _amount) external payable {
        require(msg.value == _amount * pricePerToken, "wrong payment");
        balances[msg.sender] += _amount;
        totalSupply += _amount;
    }

    // BUG: three factors, none bounded. The reward wraps to whatever the staker arranges.
    function stake(uint256 _amount) external {
        require(balances[msg.sender] >= _amount, "insufficient");
        balances[msg.sender] -= _amount;
        staked[msg.sender] += _amount;
        stakedAt[msg.sender] = block.timestamp;
    }

    function claimReward() external {
        uint256 reward = staked[msg.sender] * rewardRate * (block.timestamp - stakedAt[msg.sender]);
        stakedAt[msg.sender] = block.timestamp;
        balances[msg.sender] += reward;
    }

    function setRewardRate(uint256 _rate) external {
        require(msg.sender == owner, "not owner");
        rewardRate = _rate;
    }
}
