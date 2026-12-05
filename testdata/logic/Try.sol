// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Calls that are caught: what a failed call
// leaves, which branch takes which failure, and what is handed on.
pragma solidity >=0.6.2 <0.9.0;

interface IOracle {
    function price(address asset) external view returns (uint256);
    function push(uint256 value) external returns (bool);
}

contract Try {
    uint256 public last;
    uint256 public failures;
    string public reason;
    bytes public raw;

    function read(IOracle oracle, address asset) external returns (uint256) {
        try oracle.price(asset) returns (uint256 p) {
            last = p;
            return p;
        } catch {
            failures += 1;
            return 0;
        }
    }

    function readReason(IOracle oracle, address asset) external {
        try oracle.price(asset) returns (uint256 p) {
            last = p;
        } catch Error(string memory why) {
            reason = why;
        } catch (bytes memory data) {
            raw = data;
        }
    }

    function pushOrCount(IOracle oracle, uint256 value) external returns (bool ok) {
        try oracle.push(value) returns (bool pushed) {
            ok = pushed;
        } catch {
            failures += 1;
        }
        last = value;
    }

    function twice(IOracle first, IOracle second, address asset) external returns (uint256 sum) {
        try first.price(asset) returns (uint256 a) {
            sum = a;
        } catch {
            sum = 1;
        }
        try second.price(asset) returns (uint256 b) {
            sum += b;
        } catch {
            sum += 2;
        }
        last = sum;
    }
}
