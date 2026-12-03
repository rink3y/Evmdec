// SPDX-License-Identifier: MIT
// A decompiler fixture, never to be deployed. Arguments and results that are not one word:
// byte strings, arrays, structs, and the hashing and encoding done over them.
pragma solidity >=0.6.0 <0.9.0;
pragma experimental ABIEncoderV2;

contract Abi {
    struct Order {
        address maker;
        uint256 amount;
        uint64 expiry;
        bool buy;
    }

    struct Batch {
        uint256 id;
        uint256[] values;
    }

    mapping(bytes32 => bool) public seen;
    bytes32 public root;
    address public signer;
    Order public lastOrder;
    uint256 public total;

    function bytesLen(bytes calldata b) external pure returns (uint256) { return b.length; }
    function byteAt(bytes calldata b, uint256 i) external pure returns (bytes1) { return b[i]; }
    function slice(bytes calldata b, uint256 from, uint256 to) external pure returns (bytes memory) {
        bytes calldata part = b[from:to];
        return part;
    }
    function echo(string calldata s) external pure returns (string memory) { return s; }
    function join(string calldata a, string calldata b) external pure returns (string memory) { return string(abi.encodePacked(a, b)); }
    function same(string calldata a, string calldata b) external pure returns (bool) { return keccak256(bytes(a)) == keccak256(bytes(b)); }

    function firstFour(bytes calldata b) external pure returns (bytes4) {
        require(b.length >= 4, "short");
        return bytes4(b[0]) | (bytes4(b[1]) >> 8) | (bytes4(b[2]) >> 16) | (bytes4(b[3]) >> 24);
    }

    function sumArray(uint256[] calldata xs) external pure returns (uint256 s) {
        for (uint256 i = 0; i < xs.length; i++) s += xs[i];
    }

    function sumMemory(uint256[] memory xs) public pure returns (uint256 s) {
        for (uint256 i = 0; i < xs.length; i++) s += xs[i];
    }

    function squares(uint256 n) external pure returns (uint256[] memory out) {
        require(n <= 16, "too many");
        out = new uint256[](n);
        for (uint256 i = 0; i < n; i++) out[i] = i * i;
    }

    function fixedIn(uint256[3] calldata xs) external pure returns (uint256) { return xs[0] + xs[1] * xs[2]; }

    function maxOf(uint256[] calldata xs) external pure returns (uint256 m, uint256 at) {
        for (uint256 i = 0; i < xs.length; i++) {
            if (xs[i] > m) {
                m = xs[i];
                at = i;
            }
        }
    }

    function submit(Order calldata o) external {
        require(o.expiry > block.timestamp, "expired");
        require(o.maker == msg.sender, "maker");
        lastOrder = Order(o.maker, o.amount, o.expiry, o.buy);
        total += o.amount;
    }

    function orderHash(Order memory o) public pure returns (bytes32) {
        return keccak256(abi.encode(o.maker, o.amount, o.expiry, o.buy));
    }

    function getOrder() external view returns (Order memory) { return lastOrder; }

    function batchSum(Batch calldata b) external pure returns (uint256 s) {
        s = b.id;
        for (uint256 i = 0; i < b.values.length; i++) s += b.values[i];
    }

    function buySum(Order[] calldata os) external pure returns (uint256 s) {
        for (uint256 i = 0; i < os.length; i++) {
            if (os[i].buy) s += os[i].amount;
        }
    }

    function nestedSum(uint256[][] calldata m) external pure returns (uint256 s) {
        for (uint256 i = 0; i < m.length; i++) {
            for (uint256 j = 0; j < m[i].length; j++) s += m[i][j];
        }
    }

    function hashPacked(address a, uint256 b, bytes32 c) external pure returns (bytes32) { return keccak256(abi.encodePacked(a, b, c)); }
    function hashEncode(address a, uint256 b) external pure returns (bytes32) { return keccak256(abi.encode(a, b)); }
    function hashShort(uint8 a, uint16 b) external pure returns (bytes32) { return keccak256(abi.encodePacked(a, b)); }
    function sha(bytes calldata b) external pure returns (bytes32) { return sha256(b); }
    function recover(bytes32 h, uint8 v, bytes32 r, bytes32 s) external pure returns (address) { return ecrecover(h, v, r, s); }

    function signedBy(bytes32 h, uint8 v, bytes32 r, bytes32 s) external view returns (bool) {
        bytes32 digest = keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", h));
        return ecrecover(digest, v, r, s) == signer;
    }

    function claimOnce(bytes32 id) external {
        require(!seen[id], "seen");
        seen[id] = true;
    }

    function inTree(bytes32 leaf, bytes32[] calldata proof) external view returns (bool) {
        bytes32 h = leaf;
        for (uint256 i = 0; i < proof.length; i++) {
            h = h < proof[i] ? keccak256(abi.encodePacked(h, proof[i])) : keccak256(abi.encodePacked(proof[i], h));
        }
        return h == root;
    }

    function decodePair(bytes calldata data) external pure returns (address a, uint256 b) {
        (a, b) = abi.decode(data, (address, uint256));
    }

    function encodeSel(address to, uint256 v) external pure returns (bytes memory) { return abi.encodeWithSelector(0xa9059cbb, to, v); }
    function encodeSig(address to, uint256 v) external pure returns (bytes memory) { return abi.encodeWithSignature("transfer(address,uint256)", to, v); }
    function triple(uint256 a) external pure returns (uint256, uint256, bool) { return (a / 2, a % 2, a > 100); }
    function sig() external pure returns (bytes4) { return msg.sig; }

    function many(bytes[] calldata data) external returns (bytes[] memory results) {
        results = new bytes[](data.length);
        for (uint256 i = 0; i < data.length; i++) {
            (bool ok, bytes memory r) = address(this).delegatecall(data[i]);
            require(ok, "inner call failed");
            results[i] = r;
        }
    }
}
