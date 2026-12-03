// A decompiler fixture, never to be deployed. An auction and a stake in the style of 2019.
pragma solidity ^0.5.0;

contract Old05 {
    address payable public beneficiary;
    uint256 public deadline;
    address public highestBidder;
    uint256 public highestBid;
    mapping(address => uint256) public pendingReturns;
    bool public ended;
    uint256[] public bids;
    mapping(address => uint256) public stakeOf;
    mapping(address => uint256) public since;
    uint256 public rewardPerDay = 5;

    event Bid(address indexed who, uint256 amount);
    event End(address winner, uint256 amount);

    function bid() external payable {
        require(now <= deadline, "over");
        require(msg.value > highestBid, "low");
        if (highestBid != 0) pendingReturns[highestBidder] += highestBid;
        highestBidder = msg.sender;
        highestBid = msg.value;
        bids.push(msg.value);
        emit Bid(msg.sender, msg.value);
    }

    function withdraw() external returns (bool) {
        uint256 a = pendingReturns[msg.sender];
        if (a > 0) {
            pendingReturns[msg.sender] = 0;
            if (!msg.sender.send(a)) {
                pendingReturns[msg.sender] = a;
                return false;
            }
        }
        return true;
    }

    // BUG: the ether leaves before the amount owed is cleared.
    function withdrawCall() external {
        uint256 a = pendingReturns[msg.sender];
        (bool ok, ) = msg.sender.call.value(a)("");
        require(ok, "send failed");
        pendingReturns[msg.sender] = 0;
    }

    function end() external {
        require(now >= deadline, "not yet");
        require(!ended, "ended");
        ended = true;
        emit End(highestBidder, highestBid);
        beneficiary.transfer(highestBid);
    }

    function stake() external payable {
        stakeOf[msg.sender] += msg.value;
        since[msg.sender] = now;
    }

    function reward(address who) public view returns (uint256) {
        return stakeOf[who] * rewardPerDay * (now - since[who]) / 1 days / 100;
    }

    // BUG: the test is always true.
    function unstake(uint256 amount) external {
        require(stakeOf[msg.sender] - amount >= 0, "low");
        stakeOf[msg.sender] -= amount;
        msg.sender.transfer(amount + reward(msg.sender));
    }

    function average() external view returns (uint256) {
        uint256 s;
        for (uint256 i = 0; i < bids.length; i++) s += bids[i];
        return s / bids.length;
    }

    function extend(uint256 secs) external {
        require(msg.sender == beneficiary, "not beneficiary");
        deadline += secs;
    }

    // BUG: a length below the present one wraps.
    function shrink(uint256 n) external {
        require(msg.sender == beneficiary, "not beneficiary");
        bids.length -= n;
    }

    function sar(int256 a, uint256 n) external pure returns (int256) { return a >> n; }
    function narrow(uint256 a) external pure returns (uint8) { return uint8(a); }
    function add8(uint8 a, uint8 b) external pure returns (uint8) { return a + b; }
    function addI8(int8 a, int8 b) external pure returns (int8) { return a + b; }

    function decodePair(bytes memory data) public pure returns (uint256 a, address b) {
        (a, b) = abi.decode(data, (uint256, address));
    }

    function childAddress(bytes32 salt, bytes32 codeHash) external view returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(byte(0xff), address(this), salt, codeHash)))));
    }

    function() external payable {
        stakeOf[msg.sender] += msg.value;
    }
}
