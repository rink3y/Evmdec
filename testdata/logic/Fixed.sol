// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Values fixed when the contract is made, a
// library called inside the contract, and a call run in the caller's own storage.
pragma solidity >=0.6.5 <0.9.0;

library MathLib {
    function clamp(uint256 x, uint256 lo, uint256 hi) internal pure returns (uint256) {
        if (x < lo) return lo;
        if (x > hi) return hi;
        return x;
    }
    function mulDiv(uint256 a, uint256 b, uint256 d) internal pure returns (uint256) {
        require(d != 0, "zero");
        return a * b / d;
    }
}

contract Fixed {
    using MathLib for uint256;

    address public immutable deployer;
    uint256 public immutable cap;
    uint256 public constant FEE = 30;
    bytes32 public constant TAG = keccak256("fixed.tag");
    uint256 public held;
    address public logic;

    constructor() public {
        deployer = msg.sender;
        cap = 1000 ether;
    }

    function fee(uint256 amount) external pure returns (uint256) { return amount.mulDiv(FEE, 10000); }
    function bounded(uint256 x) external view returns (uint256) { return x.clamp(1, cap); }
    function isDeployer() external view returns (bool) { return msg.sender == deployer; }
    function tagged(bytes32 t) external pure returns (bool) { return t == TAG; }
    function hold(uint256 x) external { held = x.clamp(0, cap); }
    function setLogic(address l) external { require(msg.sender == deployer, "deployer"); logic = l; }
    function run(bytes calldata data) external returns (bytes memory) {
        (bool ok, bytes memory out) = logic.delegatecall(data);
        require(ok, "failed");
        return out;
    }
    function runQuiet(bytes calldata data) external returns (bool ok) {
        (ok, ) = logic.delegatecall(data);
    }
}
