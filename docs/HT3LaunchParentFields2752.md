# Frame fields at the first HT3 parent seek

[HT3LaunchParentFields2752](../src/HT3LaunchParentFields2752.lean)
recovers four 32-bit reads in both loaded images at the
[first seek on frame 256](HT3Launch2752.md). The values come from
the actual frame installer and survive the first tip and empty scans.

| Theorem or projection | Frame | Offset | Value |
| --- | ---: | ---: | --- |
| `Loaded.parent_fields` → `step` | 128 | 24 | 0 |
| `Loaded.parent_fields` → `start` | 257 | 0 | `0x48f7f8` |
| `Loaded.parent_fields` → `parent` | 256 | 20 | Frame 128 at `0x94000` |
| `Loaded.start256` | 256 | 0 | `0x48f450` |

`ParentFields.move` carries the first three reads across a run that
preserves doublewords in `[0x94000, 0x96080)` except the START/END
and STEP/CUR pairs of frame 256. Frame 256's own START shares the
word updated when END advances. Preserving START across that write
needs the lower-half readback from the insertion.

## Descending into the sibling

[Loaded.branch_fields](../src/HT3LaunchBranchFields2752.lean)
recovers both unsigned END < LIMIT checks and both LEFT pointers
from the installed heap. Frame 128 points to frame 256 and frame
257 points to frame 514. Frame 257 has STEP and CUR equal to zero.
The first return also supplies the root register `x6 = 0x92040`
and mode `x7 = 0`.

`BranchFields.move` preserves these facts when the same memory
range is protected with a third exception for frame 128's STEP/CUR
doubleword, and both registers are preserved. This allows the parent
cursor to advance before entry into its right child.
