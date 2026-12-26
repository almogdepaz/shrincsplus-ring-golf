# HT3 leaf entry and PRF loop

[TreeLeafSetup2752.lean](../src/TreeLeafSetup2752.lean) checks the same
46 instruction words at PC 5956 of the keygen image and PC 24068 of the
signing image. They run from the entry of
[`leaves(3)`](../generators/ht3_image_2752.py) to the `coefficient`
label. [TreeLeafPrf2752.lean](../src/TreeLeafPrf2752.lean) proves the
ordered HASH calls and the state at that label. Both modules use the
namespace `Alias29.U2752.TreeLeaf`.

## Entry from the tree

`keygen` and `signer` need the entry PC, x11 equal to zero for the top
tree, and the seed identified with the concatenation of the words at
addresses 24 and 16, high word first. They establish `SimRun` with the
following exact costs for the first group, including the seven
prologue instructions.

| Image | Entry PC | Coefficient PC | Steps | Cycles | One-block HASH calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Keygen | 5956 | 6140 | 118 | 1,801 | 13 |
| Signer | 24068 | 24252 | 118 | 1,801 | 13 |

## Subsequent groups

`run_group` starts 28 bytes past the leaf entry. It takes `Ready`, the
seed words and a group index `g < 35`. At this point x4 is the leaf
index `12*g` and x3 points to its first output triple. The other input
registers are x5, x10, x11 and x26. The tree index is already in memory
at `0x2008`. The group length is the smaller of twelve and the remaining
leaf count. The final group skips the instruction that caps the length.

| Group indices | Leaves | Steps | Cycles | One-block HASH calls | Coefficients to extract |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 through 33 | 12 | 111 | 1,794 | 13 | 25 |
| 34 | 4 | 62 | 713 | 5 | 9 |

The computation `queries seed g` requests `wirePrfHt 3 0 g j seed` in
ascending order from call zero through the group length inclusive. Each
iteration costs five ordinary cycles and one 130-cycle HASH. The proof
checks all eight input words, the HASH address bounds and alignment,
and the four little-endian response words for every call.

`Coefficients` gives the input registers for the first long division,
including x12 at the end of the answer array, x19 equal to 2³², x30
holding the digit count and x8 pointing to `0x5000`. The returned list
of answers agrees with memory at `0x4000 + 32*j`. `Preserved` keeps
x1, x2 and all memory outside the 64-byte packet at `0x2000` and the
actual answer array at `0x4000`. This includes both key words and the
tree caller's saved registers at `0xb2000` and `0xb2008`.

The proof ends before executing the long division. Reaching each
subsequent group head after processing the previous leaves is a
separate loop obligation.
