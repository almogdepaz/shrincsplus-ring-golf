# HT3 batch combination

The `Alias29.U2752.TopCombine` proofs cover the 33 words from combine
to the branch into filter in [the HT3 generator](../generators/ht3_image_2752.py).
[TopCombineCode](../src/TopCombineCode.lean) checks them against
`Keygen.Image2752.image` and `Signer.image` and verifies each instruction
costs one cycle. Word indices below use the tree entry as the base
(`0x1148` for keygen and `0x5808` for signing).

| Index | Keygen | Signer | Boundary |
|---:|---:|---:|---|
| 240 | `0x1508` | `0x5bc8` | matched |
| 318 | `0x1640` | `0x5d00` | combine |
| 322 | `0x1650` | `0x5d10` | left_out |
| 324 | `0x1658` | `0x5d18` | right_out |
| 332 | `0x1678` | `0x5d38` | equal labels |
| 335 | `0x1684` | `0x5d44` | old_pair |
| 342 | `0x16a0` | `0x5d60` | use |
| 351 | `0x16c4` | `0x5d84` | filter |
| 368 | `0x1708` | `0x5dc8` | offer |

## Child lists

[TopCombineRows](../src/TopCombineRows.lean) proves that `enter` sets x7
to two and loads LEFT, OUT and USED in four cycles. The left and right
child frames are adjacent. Each 4-byte list entry points to a 32-byte
record whose label is at offset 24.

[TopCombineWalk](../src/TopCombineWalk.lean) and
[TopCombineSearch](../src/TopCombineSearch.lean) prove `search` from
left_out for m left and n right entries. The outer loop resets the
right cursor for every left entry. Each comparison costs eight cycles.
A complete row of unequal labels takes 8n + 6 cycles including the
reset, end test and left advance.

- With no match, filter is reached in (8n + 6)m + 1 cycles.
- The first equal labels, at zero-based indices i and j, reach word
  332 in (8n + 6)i + 2 + 8j + 8 cycles. Registers x17 and x18 hold the
  two pointers. The left cursor still addresses entry i and the right
  cursor has advanced to j + 1.

These paths preserve memory, the frame and root registers, the mode,
and the child base and left limit. They include empty lists.

## Reusing old records

[TopCombineOld](../src/TopCombineOld.lean) takes one cycle to transfer
a root match to offer. A nonroot match loads START and COMPLETE and
reaches old_pair in three cycles.
[TopCombineScan](../src/TopCombineScan.lean) proves `scan` finds the first
record with both matching pointers in that half-open range. A skipped
record costs five cycles when the left pointer differs and seven when
only the right differs. A hit reaches use in five more cycles. Exhaustion
branches to matched in one more cycle. The scan of r old records fits
7r + 1 cycles.

[TopCombineUse](../src/TopCombineUse.lean) appends the old slot pointer,
updates USED and tests the new cursor against STOP. It returns to
right_out in six cycles if space remains and reaches filter in seven
otherwise. `Saved` specifies both 32-bit writes and preserves every other
aligned word, including the other half of a shared doubleword.
[TopCombine2752](../src/TopCombine2752.lean) composes this path with
the scan in `oldPairs`. From old_pair, the three exits fit 7r + 5 cycles
and only x8, x9 and x13 can change among the registers.

## Preconditions and scope

The local proofs take the incoming PC, aligned in-memory spans and
actual register and memory data as inputs. `Lists` supplies the child
frame span and both ranges with readable records. `scan` requires the
start and end to delimit r records. `Room` requires a writable 4-byte
entry at USED beyond the 64-byte frame. The proofs do not establish
these dynamic bounds from a previous tree traversal. They stop at the
indicated continuation PCs. A complete traversal still needs the
caller to connect matched, offer, filter and subsequent visits to
right_out and account for the total number of such visits.
