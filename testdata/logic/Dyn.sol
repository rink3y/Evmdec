// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Lists, bytes and text in storage: grown,
// shrunk, cleared, copied, short and long.
pragma solidity >=0.6.0 <0.9.0;

contract Dyn {
    uint256[] public numbers;
    address[] public people;
    bytes public blob;
    string public text;
    mapping(address => uint256[]) public owned;
    uint8[] public small;

    function push(uint256 x) external { numbers.push(x); }
    function pushTwo(uint256 x, uint256 y) external { numbers.push(x); numbers.push(y); }
    function pop() external { numbers.pop(); }
    function set(uint256 at, uint256 x) external { numbers[at] = x; }
    function clear() external { delete numbers; }
    function length() external view returns (uint256) { return numbers.length; }
    function last() external view returns (uint256) { return numbers[numbers.length - 1]; }
    function sum() external view returns (uint256 s) { for (uint256 i = 0; i < numbers.length; i++) s += numbers[i]; }
    function swapEnds() external {
        uint256 n = numbers.length;
        require(n >= 2, "short");
        (numbers[0], numbers[n - 1]) = (numbers[n - 1], numbers[0]);
    }
    function removeAt(uint256 at) external {
        numbers[at] = numbers[numbers.length - 1];
        numbers.pop();
    }

    function join(address who) external { people.push(who); }
    function has(address who) external view returns (bool) {
        for (uint256 i = 0; i < people.length; i++) if (people[i] == who) return true;
        return false;
    }

    function give(address to, uint256 id) external { owned[to].push(id); }
    function ownedCount(address who) external view returns (uint256) { return owned[who].length; }

    function addSmall(uint8 x) external { small.push(x); }
    function smallSum() external view returns (uint256 s) { for (uint256 i = 0; i < small.length; i++) s += small[i]; }

    function setBlob(bytes calldata b) external { blob = b; }
    function blobLength() external view returns (uint256) { return blob.length; }
    function setText(string calldata t) external { text = t; }
    function sameText(string calldata t) external view returns (bool) { return keccak256(bytes(t)) == keccak256(bytes(text)); }
    function all() external view returns (uint256[] memory) { return numbers; }
}
