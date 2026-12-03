// A decompiler fixture, never to be deployed. A call that names no function buys, as a
// call of buyNow() does. The optimizer keeps one copy of the code for both.
pragma solidity 0.4.26;

contract Fallback04 {
    mapping(address => uint256) public boughtBy;
    uint256 public perEther = 100;
    address public lastBuyer;
    uint256 public purchases;

    function () public payable {
        buyNow();
    }

    function buyNow() public payable {
        boughtBy[msg.sender] += msg.value * perEther;
        lastBuyer = msg.sender;
        purchases += 1;
    }
}
