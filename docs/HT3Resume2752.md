# Pending HT3 draws on frames 4 and 3

[Resume.reach](../src/HT3ResumeKeygen2752.lean) starts at the
[frame-5 full handler](HT3FrameFive2752.md), PC `0x15f8` in keygen
and `0x5cb8` in signing. The frame-5 batch returns to seek on frame 4
with `x7 = 1`. The frame-4 batch returns in the same mode on frame 3.
Either pass can now start with a live partner cursor or a fresh draw.
Neither frame has to be full or exhausted.

## Inputs and execution

The [frame-5 inputs](../src/HT3FrameFiveLayout2752.lean) still supply
the incoming counts and filtered lists. [Lists.ready](../src/HT3ResumeLengths2752.lean)
reads four more START words from the installed heap. For each child
the live COMPLETE must equal START plus 32 times a length within its
capacity. These are the lengths **before** filtering.

| Resumed frame | Children | START addresses | Capacity per child |
| --- | --- | --- | ---: |
| 4 | 8 and 9 | `0x2256f0`, `0x22efa8` | 543 |
| 3 | 6 and 7 | `0x1f0fb0`, `0x20b350` | 1,492 |

Each STEP is at most 2,984. A nonzero CUR requires STEP below 2,984
and an eight-byte aligned cursor between `0x2060` and the end of
memory. [prepare](../src/HT3ResumeDraw2752.lean) follows the live
cursor or tests the sum of the two completed lengths in either order.
[The row proof](../src/HT3ResumeRow2752.lean) checks the drawn
entry and clips its partner range. Frames 8 and 9 have different
START residues modulo 32. [partners](../src/HT3ResumeScan2752.lean)
counts the slots strictly below the clipped end using ceiling division,
including an empty range when CUR is already past that end.

[The loop](../src/HT3ResumeLoop2752.lean) decreases
`(2984 − STEP) + (capacity − record count)`. A miss increments STEP
and clears CUR. A match saves the next cursor, issues one HASH and
[increments END](../src/HT3ResumeInsert2752.lean) for every answer.
[Frame 4](../src/HT3ResumeFour2752.lean) supplies its updated COMPLETE
and output list. [Frame 3](../src/HT3ResumeThree2752.lean) keeps these
and the earlier frame-2 cursor through its own pending reads. The
existing [frame-2 pass](HT3PendingRead2752.md) then finishes the tree.

## Costs and scope

Let k, r and j be the incoming frame-2, frame-3 and frame-4 record
counts. For every fixed answer function and any fuel, the keygen
compression bounds from frame 5, including the three final packets,
are as follows.

| Available evidence | Bound |
| --- | ---: |
| [Both frames full or exhausted](../src/HT3FrameFiveKeygen2752.lean) | 24,536 − k |
| [Both pending passes allowed](../src/HT3ResumeKeygen2752.lean) | 24,536 − k + (1,492 − j) + (7,183 − r) |

The additional terms cover one call per unused record. The earlier
bound remains sharper if a frame is exhausted with room left. The tree
uses one block per call and costs steps plus 147 cycles per block.
Signing stops at the tree return. With at least `Resume.limit z + 98`
fuel, keygen writes the public key and reaches successful HALT.

`installed_bound` executes the post-leaf installation. The preceding
lazy traversal must still reach the frame-5 batch with the stated
registers, lists, cursors and preserved words. The structural step
bound proves termination of this suffix. The overall cycle limit and
earlier charges remain open.
