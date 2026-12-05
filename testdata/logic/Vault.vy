# A decompiler fixture, never to be deployed. Vyper: balances, a guarded entry, an event,
# a loop over a fixed range, and arithmetic the compiler tests.
# pragma version 0.4.0

event Moved:
    sender: indexed(address)
    receiver: indexed(address)
    amount: uint256

owner: public(address)
total: public(uint256)
balances: public(HashMap[address, uint256])
limits: public(HashMap[address, uint256])
history: public(uint256[8])
cursor: public(uint256)

@deploy
def __init__():
    self.owner = msg.sender

@external
def claim():
    assert self.owner == empty(address), "taken"
    self.owner = msg.sender

@external
@payable
def deposit():
    self.balances[msg.sender] += msg.value
    self.total += msg.value

@external
def credit(to: address, amount: uint256):
    assert msg.sender == self.owner, "owner"
    self.balances[to] += amount
    self.total += amount

@external
def move(to: address, amount: uint256) -> bool:
    assert self.balances[msg.sender] >= amount, "balance"
    self.balances[msg.sender] -= amount
    self.balances[to] += amount
    log Moved(msg.sender, to, amount)
    return True

@external
def setLimit(who: address, limit: uint256):
    assert msg.sender == self.owner
    self.limits[who] = limit

@external
@view
def within(who: address, amount: uint256) -> bool:
    return amount <= self.limits[who]

@external
def record(amount: uint256):
    self.history[self.cursor % 8] = amount
    self.cursor += 1

@external
@view
def recent() -> uint256:
    s: uint256 = 0
    for i: uint256 in range(8):
        s += self.history[i]
    return s

@external
@pure
def scaled(x: uint256, num: uint256, den: uint256) -> uint256:
    return x * num // den

@external
@pure
def narrow(x: uint256) -> uint8:
    return convert(x, uint8)

@external
@pure
def signed(a: int128, b: int128) -> int128:
    return a - b
