// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Calls to other contracts: by interface and by
// hand, with and without a test of the answer, sends of ether, try and catch, and creation.
pragma solidity >=0.6.2 <0.9.0;

interface IToken {
    function balanceOf(address who) external view returns (uint256);
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
    function decimals() external view returns (uint8);
}

interface IOracle {
    function latest() external view returns (uint256 price, uint256 updatedAt);
}

interface IHook {
    function onReceive(address from, uint256 amount, bytes calldata data) external returns (bytes4);
}

contract Child {
    address public creator;
    uint256 public tag;

    constructor(uint256 t) public payable {
        creator = msg.sender;
        tag = t;
    }
}

contract Calls {
    IToken public token;
    IOracle public oracle;
    address public owner;
    uint256 public lastPrice;
    mapping(address => uint256) public deposits;
    address public lastChild;
    bytes public lastData;

    function setRefs(address t, address o) external {
        require(msg.sender == owner, "not owner");
        token = IToken(t);
        oracle = IOracle(o);
    }

    function tokenBalance(address who) external view returns (uint256) {
        return token.balanceOf(who);
    }

    function pull(uint256 amount) external {
        require(token.transferFrom(msg.sender, address(this), amount), "transfer failed");
        deposits[msg.sender] += amount;
    }

    // BUG: the answer of the token is not looked at.
    function pullNoTest(uint256 amount) external {
        token.transferFrom(msg.sender, address(this), amount);
        deposits[msg.sender] += amount;
    }

    function pushOut(address to, uint256 amount) external {
        deposits[msg.sender] -= amount;
        token.transfer(to, amount);
    }

    function refreshPrice() external {
        (uint256 p, uint256 t) = oracle.latest();
        require(block.timestamp - t < 1 hours, "stale");
        lastPrice = p;
    }

    function valueOf(address who) external view returns (uint256) {
        (uint256 p, ) = oracle.latest();
        return token.balanceOf(who) * p / (10 ** uint256(token.decimals()));
    }

    function depositEth() external payable {
        deposits[msg.sender] += msg.value;
    }

    // BUG: the ether leaves before the balance is lowered.
    function withdrawEarly(uint256 amount) external {
        require(deposits[msg.sender] >= amount, "low");
        (bool ok, ) = msg.sender.call{value: amount}("");
        require(ok, "send failed");
        deposits[msg.sender] -= amount;
    }

    function withdrawLate(uint256 amount) external {
        require(deposits[msg.sender] >= amount, "low");
        deposits[msg.sender] -= amount;
        (bool ok, ) = msg.sender.call{value: amount}("");
        require(ok, "send failed");
    }

    function withdrawTransfer(uint256 amount) external {
        deposits[msg.sender] -= amount;
        payable(msg.sender).transfer(amount);
    }

    // BUG: a failed send is not noticed.
    function withdrawSend(uint256 amount) external returns (bool) {
        deposits[msg.sender] -= amount;
        return payable(msg.sender).send(amount);
    }

    function withdrawSendTested(uint256 amount) external {
        deposits[msg.sender] -= amount;
        require(payable(msg.sender).send(amount), "send failed");
    }

    function forward(address target, bytes calldata data) external payable returns (bytes memory) {
        (bool ok, bytes memory ret) = target.call{value: msg.value}(data);
        require(ok, "call failed");
        return ret;
    }

    function forwardNoTest(address target, bytes calldata data) external returns (bool) {
        (bool ok, ) = target.call(data);
        return ok;
    }

    function delegate(address impl, bytes calldata data) external returns (bytes memory) {
        require(msg.sender == owner, "not owner");
        (bool ok, bytes memory ret) = impl.delegatecall(data);
        require(ok, "delegate failed");
        return ret;
    }

    function peek(address target, bytes calldata data) external view returns (bool, bytes memory) {
        return target.staticcall(data);
    }

    function callWithGas(address target) external {
        (bool ok, ) = target.call{gas: 5000}("");
        lastPrice = ok ? 1 : 0;
    }

    function tryBalance(address who) external view returns (uint256) {
        try token.balanceOf(who) returns (uint256 b) {
            return b;
        } catch {
            return 0;
        }
    }

    function trySend(address to, uint256 amount) external returns (string memory) {
        try token.transfer(to, amount) returns (bool ok) {
            return ok ? "ok" : "refused";
        } catch Error(string memory reason) {
            return reason;
        } catch {
            return "failed";
        }
    }

    function hook(address to, uint256 amount, bytes calldata data) external {
        bytes4 answer = IHook(to).onReceive(msg.sender, amount, data);
        require(answer == IHook.onReceive.selector, "bad hook");
        deposits[to] += amount;
    }

    function spawn(uint256 tag) external returns (address) {
        Child c = new Child(tag);
        lastChild = address(c);
        return address(c);
    }

    function spawnSalted(uint256 tag, bytes32 salt) external payable {
        Child c = new Child{salt: salt, value: msg.value}(tag);
        lastChild = address(c);
    }

    function isContract(address a) external view returns (bool) {
        uint256 size;
        assembly { size := extcodesize(a) }
        return size > 0;
    }

    function thisBalance() external view returns (uint256) {
        return address(this).balance;
    }

    function sweep() external {
        require(msg.sender == owner, "not owner");
        payable(owner).transfer(address(this).balance);
    }

    function destroy() external {
        require(msg.sender == owner, "not owner");
        selfdestruct(payable(owner));
    }

    receive() external payable {
        deposits[msg.sender] += msg.value;
    }

    fallback() external payable {
        lastData = msg.data;
    }
}
