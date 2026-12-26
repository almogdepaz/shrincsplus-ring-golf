# HT3 batch dispatch, tip emission and filtering

`TopBatchCode2752` checks the 68 words from `full` through the final jump of
`filtered` in the top-layer `_batch` routine in
[`generators/ht3_image_2752.py`](../generators/ht3_image_2752.py).
In namespace `Alias29.U2752.TopBatch`, use `keygen_at` or `signer_at` for
the `CodeAt` argument. All costs below are both exact instruction counts
and exact cycle counts.

| Label | Key generation | Signing |
|---|---:|---:|
| `seek` | `0x137c` | `0x5a3c` |
| `full` | `0x15f8` | `0x5cb8` |
| `batch` | `0x15fc` | `0x5cbc` |
| `combine` | `0x1640` | `0x5d00` |
| `filter` | `0x16c4` | `0x5d84` |
| `miss` | `0x1728` | `0x5de8` |

## Dispatch

From `batch`, `restart` moves x28 to x4, sets x7 to 1, and jumps to
`seek` in three instructions. From `full` with x7 zero, `full` does the
same in four. Both preserve all memory and all other registers.

With x7 nonzero, `finish_list` executes five instructions starting at
`full`. It copies END to COMPLETE and loads LEFT into x8. A nonzero
LEFT goes to `combine`. A zero LEFT starts the tip path. The `Meta`
hypothesis identifies the frame address in x4 and requires a 4-byte
aligned frame with fields through USED in memory.

## Stable filtering

For an input sequence of 32-bit record pointers, `Listed` records the
value of each 32-bit TWIN field at offset 28. `survivors` keeps the
pointers whose fields equal zero, in input order. `compact` proves
execution of the `lone` loop in `TopBatchFilter2752`, including its last
bounds check. It costs `1 + 5*n + 3*r` for `n` inputs and `r` retained
pointers. The output cursor can coincide with the input cursor. Both
cursors must be 4-byte aligned and the record ends must precede or
coincide with the start of the output area.

In `TopBatchDispatch2752`, `root_miss` proves the one-instruction exit
from `filter` when x4 equals x6. Otherwise `filter_run` reads OUT and
USED from the frame at `f`, runs the loop in place and stores the new
USED. Its hypotheses give the input pointer and flag sequence, an
aligned input span in memory starting at or after `f+56`, an aligned
frame and `f ≥ 64`. The four setup instructions and the final three
or five instructions are additional to the loop cost. When `f-64`
equals x6 the exit goes to `combine`, preserving x7. Otherwise it sets
x7 to 1 and jumps to `seek`. Both set x4 to `f-64`.

## Entire second-pass tip path

In `TopBatchTips2752`, `finish_tip` takes x7
nonzero and a `Tip` at `full`. This identifies a nonroot frame with
LEFT zero and `n` records of 32 bytes between START and END. The frame
through USED, records and space for `n` output pointers must be aligned
to four bytes, in bounds and ordered without overlap. `emit_all`
materializes the pointers and derives the filter's input sequence
directly from the original records in `11 + 5*n` instructions.
`finish_tip` includes filtering and transfer to the previous frame.
The total cost is `19 + 10*n + 3*r` on the `combine` exit and
`21 + 10*n + 3*r` on the `seek` exit.

`FinishedTip` gives COMPLETE, USED, the retained pointer sequence, the
exit PC, x4 and x7, and preservation of registers outside x4, x7–x9
and x13–x15. It gives both a 32-bit frame excluding COMPLETE, USED
and the emitted array and a 64-bit frame for disjoint doublewords.
`Filtered` gives the corresponding sharper frame for the filter alone,
which only writes USED and the retained prefix.

The statements use the observed TWIN fields. Establishing how those
fields were computed, running the internal pair combination and
continuing from the exit PCs are separate proof obligations.
