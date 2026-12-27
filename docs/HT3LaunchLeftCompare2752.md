# Returning from the second left draw

`Group.LeftReturn.compare` handles a lazy return from the left child
of a nonroot parent at STEP two. The draw uses the second left slot.
The scan compares its low 32-bit label with the first right label.
Only the parent STEP/CUR doubleword can change. The right list supplies
the saved cursor on a hit.

| Segment | Instructions and cycles |
| --- | ---: |
| Resume and read parent | 6 |
| Select slots | 9 |
| Read drawn label | 1 |
| First match or one-slot exhaustion | 9 |
| Total | 25 |

`Group.Appended.left_return` supplies the second slot from an append
with one older record. `Group.Refilled.compare` applies the transition
after the [first refill](HT3LaunchRefill2752.md). Both paths retain
the installed heap, list bounds and signer marks. They add no HASH.

`Group.Compared256.branches` reads the actual label at `0x4bbcb8`.
The new left record at `0x4bbb70` has label zero in every twin case.

| Right label | Next PC in keygen / signer | STEP | CUR | Continuation |
| --- | --- | ---: | --- | --- |
| Zero | `0x1508` / `0x5bc8` | 2 | `0x4bbcd8` | Pair at frame 256, one older record |
| Nonzero | `0x137c` / `0x5a3c` | 3 | 0 | Seek and draw at frame 256 |

The pair case exposes `TopHash.PairReady`, header `0x3200` and
`Matched.Table t 1 1` with the next slot at `0x48f470`.

## The loaded path

The right label is always zero on the path from the loaders.
`Loaded.first_insert_label` starts with the label written at frame
513. The first pair at frame 256 leaves that label in place at
`0x4bbcd0`. The third and fourth seeks carry the same witness.
`FourRun.other_record` checks a word against each of the seven output
slots of a four-tip group. This covers the right label even though it
lies above the parent slot at `0x3c5790`. The final refill at frame 512
can flag a twin, but its two slots end at `0x4bbb90`.

`Loaded.after_refill64` therefore needs no hypothesis about that label.
A miss at 64 always reaches the matched pair at 256. A match at 64
continues to seek 520. The suffix lengths below start just after the
comparison at 64. Every row adds one compression.

| Frame 64 | Frame 512 scan | Destination | Instructions | Cycles |
| --- | --- | --- | ---: | ---: |
| Match | No refill | Seek 520 | 140 | 287 |
| Miss | Low limb differs | Pair 256 | 216 | 363 |
| Miss | High limb differs | Pair 256 | 218 | 365 |
| Miss | Twin | Pair 256 | 219 | 366 |

`keygen_after_refill64` and `signer_after_refill64` each use the
corresponding 2,752-byte submission image with arbitrary other images.
Both reach 380,738 cumulative compressions. Signing retains all
389,340 mark witnesses.

| Loader | Maximum instructions | Maximum cycles |
| --- | ---: | ---: |
| Keygen | 29,277,993 | 87,100,227 |
| Signing | 31,227,985 | 89,051,455 |

At the pair cut the next HASH and the scan of the older record in
frame 256 remain to be executed.
