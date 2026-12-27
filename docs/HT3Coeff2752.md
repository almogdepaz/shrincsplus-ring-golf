# All 412 retained HT3 leaves in the 2,752-byte signer

[HT3Coeff.signer](../src/HT3Coeff2752.lean) starts with PC `0x5808`,
`x11 = 0` and a 32-byte secret key in the input buffer. For any fixed
hash it reaches PC `0x583c` in **31,165,296 instructions, 88,986,561
cycles and 380,723 HASH blocks**. The counts include entry and setup
of the packet following the leaf loop.

At that state, `Built.outputs` identifies all 389,340 split-bank marks
with [Top.leaves](../src/Top2752Leaves.lean) evaluated under that hash.
`Built.triples` identifies the 412 three-node records beginning at
`0x80000` with the entries of `Top.triples` in scan order.
The proof takes the PRF seed from the key buffer and derives the
coefficients, starting nodes, intermediate marks and endpoints.

## How the group proofs compose

1. The [single-group proof](HT3CoeffGroup.md) supplies every retained
   mark and exported triple for that group.
2. [HT3Coeff.groups](../src/HT3CoeffGroups.lean) uses the actual
   35-group loop and carries each finished group's data through all
   later groups. The caller's packet setup preserves both arrays.
3. [HT3Coeff.leaf_eq](../src/HT3CoeffWalk.lean) follows `Top.walk`.
   At leaf `f` it uses the coefficient list for group `f/12`, refreshing
   that list exactly when `f % 12 = 0`.

## Link to disclosure

For successful `Top.cached` and `open3` results, `Built.opened` gives
the ideal marks and exported triple for the chosen leaf.
`Built.disclose` then supplies the [zero-HASH copy](HT3Disclose2752.md)
and connects its output to the earlier store trace. The intervening
scan still needs to establish the reveal entry and preserve the 22
selected slots. This proof ends before the heap scan and makes no
claim about which opening it selects.
