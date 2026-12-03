// A decompiler fixture, never to be deployed. A token in the style of 2018: a SafeMath
// library beside raw arithmetic, a fallback that buys, sends nobody tests, an array length
// set by hand.
pragma solidity ^0.4.24;

library SafeMath {
    function mul(uint256 a, uint256 b) internal pure returns (uint256) {
        if (a == 0) return 0;
        uint256 c = a * b;
        require(c / a == b);
        return c;
    }

    function div(uint256 a, uint256 b) internal pure returns (uint256) {
        require(b > 0);
        return a / b;
    }

    function sub(uint256 a, uint256 b) internal pure returns (uint256) {
        require(b <= a);
        return a - b;
    }

    function add(uint256 a, uint256 b) internal pure returns (uint256) {
        uint256 c = a + b;
        require(c >= a);
        return c;
    }
}

contract Old04 {
    using SafeMath for uint256;

    struct Lock {
        uint256 amount;
        uint256 release;
    }

    string public name = "Old";
    uint8 public decimals = 18;
    uint256 public totalSupply;
    address public owner;
    mapping(address => uint256) balances;
    mapping(address => mapping(address => uint256)) allowed;
    bool public stopped;
    uint256 public rate = 100;
    address[] public holders;
    mapping(address => Lock) public locks;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    modifier onlyOwner() {
        require(msg.sender == owner);
        _;
    }

    modifier running() {
        require(!stopped);
        _;
    }

    constructor() public {
        owner = msg.sender;
    }

    function () public payable {
        buy();
    }

    function buy() public payable running {
        uint256 tokens = msg.value.mul(rate);
        balances[msg.sender] = balances[msg.sender].add(tokens);
        totalSupply = totalSupply.add(tokens);
        holders.push(msg.sender);
        emit Transfer(address(0), msg.sender, tokens);
    }

    function balanceOf(address who) public view returns (uint256) {
        return balances[who];
    }

    function allowance(address from, address spender) public view returns (uint256) {
        return allowed[from][spender];
    }

    function transfer(address to, uint256 value) public running returns (bool) {
        require(to != address(0));
        balances[msg.sender] = balances[msg.sender].sub(value);
        balances[to] = balances[to].add(value);
        emit Transfer(msg.sender, to, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) public running returns (bool) {
        allowed[from][msg.sender] = allowed[from][msg.sender].sub(value);
        balances[from] = balances[from].sub(value);
        balances[to] = balances[to].add(value);
        emit Transfer(from, to, value);
        return true;
    }

    function approve(address spender, uint256 value) public returns (bool) {
        allowed[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    // BUG: no SafeMath.
    function rawTransfer(address to, uint256 value) public {
        balances[msg.sender] -= value;
        balances[to] += value;
    }

    // BUG: the product wraps.
    function batch(address[] to, uint256 value) public {
        uint256 amount = to.length * value;
        require(balances[msg.sender] >= amount);
        balances[msg.sender] -= amount;
        for (uint256 i = 0; i < to.length; i++) {
            balances[to[i]] += value;
        }
    }

    // BUG: now + time wraps.
    function lock(uint256 amount, uint256 time) public {
        balances[msg.sender] = balances[msg.sender].sub(amount);
        locks[msg.sender] = Lock(amount, now + time);
    }

    function unlock() public {
        Lock storage l = locks[msg.sender];
        require(now >= l.release);
        uint256 a = l.amount;
        l.amount = 0;
        balances[msg.sender] += a;
    }

    function withdraw(uint256 amount) public onlyOwner {
        owner.transfer(amount);
    }

    // BUG: a failed send is not noticed.
    function refund() public {
        uint256 t = balances[msg.sender];
        balances[msg.sender] = 0;
        msg.sender.send(t / rate);
    }

    function oldCall(address target, bytes data) public onlyOwner returns (bool) {
        return target.call.value(0)(data);
    }

    function stop() public onlyOwner { stopped = true; }
    function setRate(uint256 r) public onlyOwner { rate = r; }
    function kill() public onlyOwner { selfdestruct(owner); }
    function holderCount() public view returns (uint256) { return holders.length; }

    // BUG: a length below the present one wraps.
    function dropHolders(uint256 n) public onlyOwner {
        holders.length -= n;
    }

    function hash(bytes data) public pure returns (bytes32) { return keccak256(data); }
    // Before 0.5 a signed shift right divides, so it rounds toward zero.
    function halve(int256 a) public pure returns (int256) { return a >> 1; }
    function unit() public view returns (uint256) { return 10 ** uint256(decimals); }
    function add8(uint8 a, uint8 b) public pure returns (uint8) { return a + b; }

    function small() public pure returns (uint256 s) {
        for (uint8 i = 0; i < 10; i++) s += i;
    }
}
