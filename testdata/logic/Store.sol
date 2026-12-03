// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Storage: fields packed into one slot, structs
// in mappings and arrays, strings and byte strings, enums, and what deleting them does.
pragma solidity >=0.6.0 <0.9.0;

contract Store {
    struct Packed {
        uint8 kind;
        uint16 level;
        bool active;
        address owner;
        uint64 stamp;
    }

    struct Wide {
        uint256 amount;
        uint128 a;
        uint128 b;
        address who;
        string note;
    }

    enum Phase { Idle, Open, Closed, Settled }

    Packed public packed;
    mapping(address => Wide) public wides;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(uint256 => Packed) public byId;
    uint256[] public list;
    Packed[] public records;
    string public name;
    bytes public blob;
    uint256[4] public fixedArr;
    Phase public phase;
    bool public flagA;
    bool public flagB;
    uint8 public tiny;
    int16 public sshort;
    mapping(address => uint256[]) public perUser;
    address[] public members;

    function setKind(uint8 k) external { packed.kind = k; }
    function setLevel(uint16 l) external { packed.level = l; }
    function toggle() external { packed.active = !packed.active; }
    function setOwner(address o) external { packed.owner = o; }
    function touch() external { packed.stamp = uint64(block.timestamp); }
    function bumpLevel() external { packed.level += 1; }
    function clearPacked() external { delete packed; }

    function setAll(uint8 k, uint16 l, bool a, address o) external {
        packed = Packed(k, l, a, o, uint64(block.timestamp));
    }

    function readPacked() external view returns (uint256) {
        return uint256(packed.kind) + packed.level + (packed.active ? 1 : 0);
    }

    function setWide(uint256 amount, uint128 a, uint128 b) external {
        Wide storage w = wides[msg.sender];
        w.amount = amount;
        w.a = a;
        w.b = b;
        w.who = msg.sender;
    }

    function moveWide(uint128 x) external {
        wides[msg.sender].a += x;
        wides[msg.sender].b -= x;
    }

    function setNote(string calldata s) external { wides[msg.sender].note = s; }
    function clearWide() external { delete wides[msg.sender]; }

    function approve(address s, uint256 v) external { allowance[msg.sender][s] = v; }
    function spend(address from, uint256 v) external { allowance[from][msg.sender] -= v; }

    function setById(uint256 id, uint8 k, bool a) external {
        byId[id].kind = k;
        byId[id].active = a;
    }

    function push(uint256 v) external { list.push(v); }
    function pop() external { list.pop(); }
    function listLength() external view returns (uint256) { return list.length; }
    function setAt(uint256 i, uint256 v) external { list[i] = v; }
    function swap(uint256 i, uint256 j) external { (list[i], list[j]) = (list[j], list[i]); }
    function lastItem() external view returns (uint256) { return list[list.length - 1]; }

    function addRecord(uint8 k, uint16 l) external {
        records.push(Packed(k, l, true, msg.sender, uint64(block.timestamp)));
    }

    function recordOwner(uint256 i) external view returns (address) { return records[i].owner; }
    function deactivate(uint256 i) external { records[i].active = false; }
    function recordCount() external view returns (uint256) { return records.length; }

    function setName(string calldata n) external { name = n; }
    function nameLength() external view returns (uint256) { return bytes(name).length; }
    function setBlob(bytes calldata b) external { blob = b; }
    function blobByte(uint256 i) external view returns (bytes1) { return blob[i]; }
    function appendBlob(bytes1 b) external { blob.push(b); }
    function clearName() external { delete name; }

    function setFixed(uint256 i, uint256 v) external { fixedArr[i] = v; }
    function sumFixed() external view returns (uint256 s) {
        for (uint256 i = 0; i < 4; i++) s += fixedArr[i];
    }

    function advance() external {
        require(phase != Phase.Settled, "done");
        phase = Phase(uint8(phase) + 1);
    }

    function setPhase(Phase p) external { phase = p; }
    function isOpen() external view returns (bool) { return phase == Phase.Open; }
    function setFlags(bool a, bool b) external { flagA = a; flagB = b; }
    function setTiny(uint8 t) external { tiny = t; }
    function setShort(int16 s) external { sshort = s; }
    function shortPlus(int16 d) external { sshort += d; }
    function shortSign() external view returns (bool) { return sshort < 0; }

    function addFor(uint256 v) external { perUser[msg.sender].push(v); }
    function userCount(address u) external view returns (uint256) { return perUser[u].length; }
    function join() external { members.push(msg.sender); }

    function isMember(address a) external view returns (bool) {
        for (uint256 i = 0; i < members.length; i++) {
            if (members[i] == a) return true;
        }
        return false;
    }
}
