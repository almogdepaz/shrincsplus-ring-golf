# Repeated HT3 pair reuse

The `Alias29.U2752.TopBatch.Next` theorems continue the
[first internal result](TopBatchCombined2752.md) across repeated
returns to right_out. They use `TopBatch.keygen_batch` and
`TopBatch.signer_batch` for the two 2752 images.

## Entry points and results

[TopBatchNextRun](../src/TopBatchNextRun.lean) proves `run` from
right_out at `0x1658` or `0x5d18`. The incoming `Cursor` has a
current left entry i and a right index j, which may already be at
the end of the row. The output may be nonempty and has at least one
free pointer. The scan stops in one of two ways.

- The first equal pair without a reusable old slot reaches matched
  at `0x1508` or `0x5bc8`. The frame is ready, its output prefix
  remains available, and x17 and x18 identify the two child pointers.
- List exhaustion or using the last output slot runs the complete
  filter. The stable output consists of all entries whose TWIN flag
  is zero. The previous frame is selected. The PC is combine in mode
  two at the root and seek in mode one otherwise.

The final list before filtering extends the initial prefix in order.
`Trace` records the machine steps and exact cost of each turn and
the filter when reached. `Frame` preserves all aligned words outside
USED and the output allocation. The register proof also preserves
the hash ports and root address.

[TopBatchNextFull](../src/TopBatchNextFull.lean) proves `full` from
`0x15f8` or `0x5cb8` with a nonroot internal frame in nonzero mode
and empty output. It derives the cursors, includes the write of END
to COMPLETE, and calls the same repeated scan. With an empty left
list it reaches filter directly. Its frame condition is relative to
the one COMPLETE write.

## Counts

Let m and n be the child lengths, r the number of old slots and c
the output capacity. [TopBatchNextRows](../src/TopBatchNextRows.lean)
counts `(n+1)*(m-1-i) + (n+1-j)` remaining turns. Every return to
right_out reduces that count by one. End tests count even for an
empty right list.

[TopBatchNextStep](../src/TopBatchNextStep.lean) proves the following
exact instruction and cycle counts. S is the cost of the skipped old
slots, five per left mismatch or seven per right mismatch.

| Turn | Cost |
|---|---:|
| Unequal labels | 8 |
| New pair | 12 + S |
| Reuse with room remaining | 22 + S |
| Reuse filling the output | 23 + S |
| Reset right cursor for the next row | 6 |
| End the last row | 5 |

Each turn fits 7r + 16 cycles. A reuse skips at most r − 1 slots.
Filtering p pointers with q survivors adds 8 + 5p + 3q cycles on the
combine exit or 10 + 5p + 3q on the seek exit. From right_out the
bound is `(7r+16)*turns + 8c + 10`. From full the bound is
`(7r+16)*(n+1)*m + 8c + 21`.

## Data invariants and remaining scope

[TopBatchNextData](../src/TopBatchNextData.lean) defines `Layout`,
`Data`, `Entries` and `Cursor`. Frame and list addresses are
4-byte aligned. The current frame precedes the two child frames.
The old slots follow the frames. Both child pointer arrays are
beyond the output allocation and name readable records. Comparisons
use the label values read at the time of each turn. The caller
supplies the child and frame fields. For `full` they refer to the
pure COMPLETE update of the incoming memory.

[TopBatchNextReuse](../src/TopBatchNextReuse.lean) proves the two
stores extend the prefix while preserving the earlier records and
flags. Existing entries must name aligned records between START
and OUT, and STOP must agree with the stated capacity. These are
data and register conditions. The proofs require no intermediate
execution as an assumption.

A caller still needs to derive the layout and field invariants from
the outer traversal, execute matched on a new pair, and connect the
next invocation. The bound covers one scan through reuse, ending
before new-record processing or after the filter.
