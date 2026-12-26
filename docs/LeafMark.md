# HT3 chain marks and leaf dispatch

[LeafMarkCode](../src/LeafMarkCode.lean) checks the leaf initializer,
mark instructions, first two chain tests, HASH header and reply, endpoint
writer and leaf exit against the [keygen](../src/KeygenImage2752.lean)
and [signer](../src/SignImage2752.lean) images. These are the HT3 paths
in [the shared tree generator](../generators/ht3_image_2752.py).
All theorems below are in `Alias29.U2752.LeafMark`.

| Operation | Keygen PC | Signer PC |
|---|---:|---:|
| Leaf entry | 6204 | 24316 |
| Chain entry | 6212 | 24356 |
| Mark | 6324 | 24468 |
| Endpoint test | 6324 | 24488 |
| HASH header | 6556 | 24720 |
| Endpoint | 6632 | 24796 |
| Copy final three endpoints | 6668 | 24832 |

## Mark and round

[LeafMarkStore](../src/LeafMarkStore.lean) proves `leaf_start` and
`mark`. Each leaf has 945 mark positions, including the endpoints.
Chain zero uses 42 positions and the next 21 chains use 43 each. The
signer stores two doublewords at `0x830000 + 16*i` and a 32-bit word
at `0xe40000 + 4*i`. The latter store preserves every other high word,
including the other half of the same doubleword. The two pointers
advance before the endpoint test, even at the last mark. Keygen goes
straight to that test with memory unchanged. The mark plus test costs
six cycles for signing and one for keygen.

[LeafMarkRound](../src/LeafMarkRound.lean) proves the branch at digit 13,
the exact eight-word query at the header and the return to the mark for
any 256-bit answer. `answer_run` gives the successor step and the live
node in the representation of `FoldRound.result`. The header uses x15
and the four words at input offsets 32 through 56 as supplied by the
chain setup or pair loader.

[LeafMarkPlain](../src/LeafMarkPlain.lean) composes every round on
digits 0 through 12. From the first mark with `Ready` registers,
`plain_run` gives an interpreter equality for every fixed hash function
and any subsequent fuel, with an endpoint and a register and memory
frame. It needs no premises about intermediate hash answers. The caller
supplies the node, address and padding contents if it needs a particular
query. The trace charges 41 HASH calls on digit zero and 42 on the other
plain digits. Each call adds 24 ordinary cycles in keygen or 29 in
signing. The final mark and endpoint add 13 or 18 cycles respectively.
The general `terminal` theorem includes all 22 digits. The complete
plain-chain theorem stops short of the absorbing pair selection on the
last nine digits.

## Endpoint and leaf boundaries

[LeafMarkEnd](../src/LeafMarkEnd.lean) proves the three endpoint stores
and dispatch to the next chain or leaf tail in 9 instructions and 12
cycles. [LeafMarkExit](../src/LeafMarkExit.lean) and
[LeafMarkDispatch](../src/LeafMarkDispatch.lean) prove `dispatch`.
For leaf `12*g + j` the caller supplies its index, group length, offset
and source and destination registers. The tail copies the nine
doublewords of endpoints 19 through 21 from `0x61c8` to
`0x80000 + 72*(12*g + j)`, preserving all other memory. There are 34
groups of twelve and one group of four. Including this copy, continuing
a group takes 22 instructions, moving to a new group takes 24, and
returning through x1 after leaf 411 takes 25. Each takes one cycle per
instruction. The PRF, coefficient and polynomial routines between these
boundaries have separate proof obligations.
