// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. A call that may fail, and each way it
// can fail told from the others by what came back.
pragma solidity 0.8.26;

interface IThing {
    function act(uint256 x) external returns (uint256);
}

contract Caught {
    function told(address thing, uint256 x) external returns (uint256) {
        try IThing(thing).act(x) returns (uint256 got) {
            return got;
        } catch Panic(uint256 code) {
            return code + 2000;
        }
    }

    function said(address thing, uint256 x) external returns (uint256) {
        try IThing(thing).act(x) returns (uint256 got) {
            return got;
        } catch Error(string memory reason) {
            return bytes(reason).length + 1000;
        }
    }

    function kind(address thing, uint256 x) external returns (uint256) {
        try IThing(thing).act(x) returns (uint256 got) {
            return got;
        } catch (bytes memory raw) {
            return raw.length + 3000;
        }
    }
}
