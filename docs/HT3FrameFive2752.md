# HT3 from frame 5 to the keygen return

The `Alias29.U2752.HT3.FrameFive` proofs start at the full handler
on frame 5, at `0x15f8` for keygen and `0x5cb8` for signing. The
batch combines the filtered outputs of frames 10 and 11, then
returns to seek on frame 4. This supplies the frame-5 list and
length used by the [frame-4 proof](HT3Grandchild2752.md).

## Inputs at frame 5

[Input and Header](../src/HT3FrameFiveLayout2752.lean) separate
the changing counts from the installed fields. The original frame
table supplies seven additional words.

| Field | Address | Value |
| --- | --- | --- |
| Frame 4 LIMIT | `0x92108` | `0x1c82f0` |
| Frame 5 LEFT | `0x92150` | `0x92280` |
| Frame 5 PARENT | `0x92154` | `0x92080` |
| Frame 5 initial USED | `0x92174` | `0x1ee110` |
| Frame 5 STOP | `0x92178` | `0x1ef860` |
| Frame 10 OUT | `0x922b0` | `0x241020` |
| Frame 11 OUT | `0x922f0` | `0x24a8d8` |

The input requires the active frame and batch mode, current END
counts for frames 2 through 5, USED and readable slots for frames
6 through 11, and the frame-2 STEP and CUR bounds. The record
limits are 7,183 for frames 2 and 3, 1,492 for frames 4 through
7 and 543 for frames 8 through 11.

## What execution supplies

[transfer](../src/HT3FrameFiveTransfer2752.lean) proves that frame
5's COMPLETE word equals its incoming END. The filtered length n
comes from the actual survivors, and USED becomes `0x1ee110 + 4*n`.
Each survivor names a readable 32-byte record. The proof preserves
the return address, the other required headers and all four
earlier lists on frames 6 through 9.

[seek_closed_batch](../src/TopSeekClosedBatch.lean) handles either
child order. Frame 4 reaches full in four instructions at capacity.
With room remaining, it takes 25 instructions if CUR is zero and
STEP has reached the combined completed length of frames 8 and 9.
[handoff](../src/HT3FrameFiveSeek2752.lean) checks these conditions
using the original input, executes the dispatch, and supplies the
actual frame-4 inputs. Frame 3 must also be full or exhausted.
Frame 2 can still have a pending scan.

## Costs and remaining traversal

[reach](../src/HT3FrameFiveKeygen2752.lean) composes the frame-5
batch with the dispatch and the remaining tree. If k is the old
frame-2 record count, the tree uses at most 24,533 − k blocks,
including up to 1,492 new calls on frame 5. Calls equal blocks B,
and cycles equal steps plus 147B. The signer result stops at the
tree return.

[Run.keygen_halt](../src/HT3BatchContinue2752.lean) adds three
final packets, the public-key write and successful HALT when the
fuel is at least `limit z + 98`. For any fuel and fixed answer
function, `keygen_bound` gives **24,536 − k blocks** from the frame-5
handler. This bound counts the suffix only.

`installed_bound` runs the post-leaf setup and recovers the layout
from the installed heap. The intervening traversal still needs to
reach frame 5, preserve the listed fields, establish the live inputs
and justify the closure tests on frames 4 and 3 for this price.
[Pending draws on frames 4 and 3](HT3Resume2752.md) allow either
frame to resume with a live cursor or a fresh draw for an additional
allowance. The structural step bounds leave the contest cycle limit open.
