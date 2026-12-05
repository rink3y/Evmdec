// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Structs in storage: packed fields, a struct
// in a mapping, a list of structs, a struct in a struct, and copies in and out of memory.
pragma solidity >=0.6.0 <0.9.0;
pragma experimental ABIEncoderV2;

contract Structs {
    struct Slot { uint128 low; uint64 mid; uint32 high; bool flag; }
    struct Account { address owner; uint256 balance; Slot slot; }
    struct Item { uint256 id; uint256 price; }

    Slot public top;
    mapping(address => Account) public accounts;
    Item[] public items;
    mapping(uint256 => mapping(address => Item)) public offers;

    function setTop(uint128 low, uint64 mid, uint32 high, bool flag) external { top = Slot(low, mid, high, flag); }
    function setLow(uint128 low) external { top.low = low; }
    function setMid(uint64 mid) external { top.mid = mid; }
    function flip() external { top.flag = !top.flag; }
    function sumTop() external view returns (uint256) { return uint256(top.low) + top.mid + top.high; }

    function open(uint256 amount) external {
        Account storage a = accounts[msg.sender];
        a.owner = msg.sender;
        a.balance += amount;
        a.slot.mid += 1;
    }
    function move(address to, uint256 amount) external {
        Account storage from = accounts[msg.sender];
        require(from.balance >= amount, "balance");
        from.balance -= amount;
        accounts[to].balance += amount;
    }
    function balanceOf(address who) external view returns (uint256) { return accounts[who].balance; }

    function add(uint256 id, uint256 price) external { items.push(Item(id, price)); }
    function reprice(uint256 at, uint256 price) external { items[at].price = price; }
    function drop() external { items.pop(); }
    function total() external view returns (uint256 sum) {
        for (uint256 i = 0; i < items.length; i++) sum += items[i].price;
    }
    function item(uint256 at) external view returns (Item memory) { return items[at]; }
    function count() external view returns (uint256) { return items.length; }

    function offer(uint256 lot, uint256 id, uint256 price) external { offers[lot][msg.sender] = Item(id, price); }
    function best(uint256 lot, address a, address b) external view returns (uint256) {
        Item memory x = offers[lot][a];
        Item memory y = offers[lot][b];
        return x.price > y.price ? x.price : y.price;
    }
    function clear(uint256 lot) external { delete offers[lot][msg.sender]; }
}
