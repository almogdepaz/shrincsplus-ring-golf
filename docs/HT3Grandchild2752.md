# HT3 from full on frame 4

The `Alias29.U2752.HT3.Grandchild` proofs start at the last
grandchild's full handler, at `0x15f8` for keygen and `0x5cb8`
for signing. The new batch supplies the missing length, pointer
range and COMPLETE word needed by [frames 3 and 2](HT3PendingRead2752.md).

## Installed layout and inputs

[header](../src/HT3GrandchildLayout2752.lean) reads ten further
static words from the original heap, including the starts of
frames 4 and 5. `Same` records where these words must survive the
intervening traversal. The existing `Before.Preserved` covers the
[earlier fields](HT3BeforeStatic2752.md).

| Installed field | Address | Value |
| --- | --- | --- |
| Parent modulus | `0x9208c` | 256 |
| Frame 3 LIMIT | `0x920c8` | `0x176618` |
| Frame 4 START | `0x92100` | `0x1bc870` |
| Frame 4 LEFT | `0x92110` | `0x92200` |
| Frame 4 PARENT | `0x92114` | `0x92080` |
| Frame 4 USED | `0x92134` | `0x1d3d70` |
| Frame 4 STOP | `0x92138` | `0x1d54c0` |
| Frame 5 START | `0x92140` | `0x1d6c10` |
| Frame 8 OUT | `0x92230` | `0x22deb0` |
| Frame 9 OUT | `0x92270` | `0x237768` |

`Input` supplies the active register and batch mode, the prior
record counts on frames 2 through 4, the completed count on frame 5,
and the filtered lists on frames 5 through 9. Frame 2 can have a
pending cursor under the same STEP and CUR bounds as the pending
read proof. The suffix also assumes `Closed` on **frame 3**. Its
record area must be full or its CUR must be zero and STEP must
have reached the sum of the two completed child lengths.

## Execution and pricing

[transfer](../src/HT3GrandchildTransfer2752.lean) proves that the
actual frame-4 batch preserves the earlier state and returns to
seek on frame 3. Each filtered pointer names a readable aligned
record. The proof obtains this from the insertion history, the
survivor flags and the lower bound on record addresses. COMPLETE
equals START plus 32 times the old frame-4 count. These facts give
the `Ready` and `Incoming` inputs for the next two batches.

[seek](../src/HT3GrandchildSeek2752.lean) executes the four-step
capacity check or the 25-step exhausted-draw route. Both are
read-only and deliver the same full entry. The saved STEP low bit
selects the order of frames 6 and 7 in the length check.

[reach](../src/HT3GrandchildKeygen2752.lean) combines that execution
with both child batches, arbitrary pending reads on frame 2 and root
selection. Let k be the old frame-2 record count. Through the HT3
return there are at most 23,041 − k calls. Calls equal blocks B,
and cycles equal steps plus 147B. The signer result ends there.
The structural step bound adds the frame-4 budget for up to 1,492
calls and the exact seek cost to the previous suffix bound.

Keygen continues to the public-key write and successful HALT with
at least `limit + 98` fuel. For any fuel and hash function,
`keygen_bound` gives **23,044 − k blocks** from this PC, including
the three final packets. `installed_bound` executes the post-leaf
setup and exposes this conditional suffix estimate. Establishing
the intervening traversal and handling pending frame-3 rows still
remain. The step estimate does not establish a contest cycle bound.
