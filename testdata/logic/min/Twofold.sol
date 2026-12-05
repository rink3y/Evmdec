// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. One event logged in two layouts, as a
// contract that is both kinds of token logs `Transfer`: a file cannot declare the two
// apart, so it has to build without logging either in text.
pragma solidity 0.8.26;

interface Coin {
    event Transfer(address indexed from, address indexed to, uint256 value);
}

interface Deed {
    event Transfer(address indexed from, address indexed to, uint256 indexed id);
}

contract Twofold {
    uint256 public count;

    function pay(address to, uint256 value) external {
        count += value;
        emit Coin.Transfer(msg.sender, to, value);
    }

    function give(address to, uint256 id) external {
        count += 1;
        emit Deed.Transfer(msg.sender, to, id);
    }
}
