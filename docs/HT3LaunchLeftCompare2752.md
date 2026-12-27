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
