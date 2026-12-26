# First HT3 ascent to frame 128

[HT3LaunchUp2752](../src/HT3LaunchUp2752.lean) extends both image
prefixes from the first insertion in frame 256 to the seek in frame 128.
The original first seek, matched pair, insertion and ascent belong to
one execution under a fixed HASH function.

[The installed frame fields](HT3LaunchParentFields2752.md) give STEP
zero and the parent and sibling addresses. [The insertion proof](HT3LaunchInsertFrame2752.md)
keeps the words needed for these reads and confirms the updated
frame's START. The [shared return path](TopSeekZero.md) then takes
21 instructions and 21 cycles, with no additional HASH calls.

At the new seek the current frame is 128, STEP is one, CUR is zero and
the sibling's START is still `0x48f7f8`. The next draw and all later
ancestor work remain separate.

| Theorem from the loader | Seek PC | Maximum instructions | Maximum cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| `keygen_ascent` | `0x137c` | 29,276,668 | 87,097,138 | 380,726 |
| `signer_ascent` | `0x5a3c` | 31,226,660 | 89,048,366 | 380,726 |

The signer result also carries the live register witnesses for all
389,340 marks through the same endpoint. Both interpreter equalities
allow arbitrary continuation fuel.
