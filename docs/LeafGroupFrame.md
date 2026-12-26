# The HT3 tree index and the next group

Each group of leaves starts with PRF packets that read a zero tree
index from memory at `0x2008`. The header writes doublewords at
`0x2000`, `0x2010` and `0x2018`. The pair loader writes from `0x2020`
and HASH writes to `0x2040`. The new
[header_tree](../src/LeafMarkRound.lean) theorem includes the word at
`0x2008` in its frame. `LeafMark.Outside` now protects this word as well
as the existing ranges. The plain and absorbing chain proofs pass
that equality through every round to the entire group.

## PRF and conversion

In [LeafPrfBridge](../src/LeafPrfBridge.lean),
`LeafAll.CoeffEntry.of_prf` derives all converter and leaf registers
from `TreeLeaf.Coefficients` at the actual PC of either 2752 image.
The converter reads eight 32-bit limbs per 32-byte PRF answer.

`LeafAll.through` is a `SimRun` from a group head through its PRF loop
and coefficient conversion. The postcondition exposes the PRF answers,
the memory at the coefficient boundary and the first leaf entry.
The counts start at the group head, after the seven-instruction
prologue. They end just before leaf setup.

| Group | Steps | Cycles | HASH blocks |
|---|---:|---:|---:|
| 0–33 | 117,362 | 173,645 | 13 |
| 34 | 16,353 | 24,564 | 5 |

`LeafAll.from_prf` starts at the PRF exit instead. It executes the
coefficient converter and all leaves for any fixed hash function and
any remaining fuel. Both statements include coefficient conversion,
so their counts overlap.

## Repeatable state

[LeafGroupFrame](../src/LeafGroupFrame.lean) proves `Group.tree`,
`Group.keep_seed` and `Group.saved`. The post-PRF group preserves the tree
index, both seed words, x1, x2, and the saved caller and tree words
at `0xb2000` and `0xb2008`. For any `g < 34`, `Group.ready` re-establishes
the next PRF entry invariant. `Group.next_prf` uses it to start the
next group and reach its first leaf. Group 34 returns via x1, as
proved by [Group.ret](../src/LeafAllGroup.lean).

The PRF uses the existing oracle simulation interface. The complete
post-PRF group has an interpreter equality for a fixed hash function.
[The complete leaf run](LeafTreeRun.md) uses the fixed-hash PRF
trace to compose all 35 groups into a single interpreter equality.
