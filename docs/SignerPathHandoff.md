# Lower tree return, path and reveal

[SignPathReturn](../src/SignPathReturn.lean) proves
`Alias29.U2752.Signer.Scan.Attached.Return.piece` for the three lower
signer calls. It starts at the two-instruction tree epilogue with
x3 at `0xb2000` and the result PC stored there. The proof uses the
actual load and indirect return, so x1 at entry can be arbitrary.

| Tree | Epilogue | Result PC | Path | Reveal | Next PC on selection |
| --- | --- | --- | --- | --- | --- |
| HT2 | `0x5418` | `0x1c88` | `0x1c9c` | `0x1d68` | `0x41ec` (HT1) |
| HT1 | `0x4914` | `0x1e10` | `0x1e24` | `0x1f0c` | `0x3748` (HT0) |
| HT0 | `0x3e00` | `0x1f74` | `0x1f88` | `0x2054` | `0x69cc` (ring) |

## Selected pair (x10 = 1)

[SignPathDispatch](../src/SignPathDispatch.lean) joins the result test
to the [lower path](SignerLowerPath.md) and the mark copies.
`Inputs` requires the row, incoming cursor, capacity, two selected
pointers, their trail, x2 and the modulus table at the tree result.
The reveal also requires the following digit bounds in that same
state. The top reveal uses the saved HT3 row at `0x1100`, below 412.

| After | Records | Destination | Digit bounds |
| --- | --- | --- | --- |
| HT2 | 22 | `0x70a80` | First below 42, others below 43 |
| HT1 | 21 | `0x70888` | Below 54 |
| HT0 | 22 | `0x70678` | Below 43 |

Each record occupies three doublewords. `mark_eq` shows that the
lower path preserved the digits and the selected mark values in
their source banks. The final equations for the copied records
therefore refer directly to the tree result state.

[SignPathAdvance](../src/SignPathAdvance.lean) checks the next call
or jump. After HT2 and HT1 the signer clears the pad at `0x18f8`,
loads the index word from 4320, shifts it right by 19 or 9 bits into
x11, and sets x1 to the next result PC. After HT0 it jumps directly
to the ring routine.

[SignPathHandoff](../src/SignPathHandoff.lean) proves `Inputs.handoff`
from the result PC. Its `Handoff` postcondition retains the path strip,
carry, target, nonce, cursor, all revealed records, next-call arguments
and the memory frame. `Return.handoff` includes the two preceding
epilogue instructions. Bounds from the result PC are below. Add two
instructions and two cycles when starting at the epilogue.

| Selected path | Instruction bound | Cycle bound |
| --- | --- | --- |
| HT2 | 6,721 | 6,850 |
| HT1, row below 960 | 7,184 | 7,388 |
| HT1, row at least 960 | 6,500 | 6,689 |
| HT0 | 6,513 | 6,705 |

## Miss (x10 = 0) and stop (x10 = 4)

`Pending` records the paid count, retry counter, history pointers,
saved retry words and both bitmaps relative to the live scan.
`Handoff.pending` carries these data across a successful selection.
For a miss, `Return.failed` uses the live scan and pending data to
enter the [history update and retry](SignerImage2752Run.md#history-bitmap)
at the stage corresponding to the returning tree. It includes the
exhaustion case. `Return.stopped` evaluates rejection in eight cycles
including the epilogue and rejecting ECALL, with zero compressions.

`Return.piece` assumes one of these three return codes and requires
the appropriate data only on the branch using them. It has a zero
compression allowance. A continuing execution reaches the next tree
or ring with a selected pair, or the updated scan after a miss. The
tree bodies and ring execution lie outside this result.
