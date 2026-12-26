# Lower-tree returns in the 2,752-byte signer

[SignAttachedResult](../src/SignAttachedResult.lean) checks all three result
tests in [`attached`](../generators/sign_image_2752.py) against
`Alias29.U2752.Signer.image`. The theorems are in
`Alias29.U2752.Signer.Scan.Attached`.

| Tree | Call | Tree entry | Epilogue | Result | Miss | Path |
|---|---|---|---|---|---|---|
| HT2 | `0x1c84` | `0x4d18` | `0x5418` | `0x1c88` | `0x142c` | `0x1c9c` |
| HT1 | `0x1e0c` | `0x41ec` | `0x4914` | `0x1e10` | `0x143c` | `0x1e24` |
| HT0 | `0x1f70` | `0x3748` | `0x3e00` | `0x1f74` | `0x1450` | `0x1f88` |

Starting at a result PC, `dispatch` requires no register or memory
invariant. It proves the exact ordinary instructions and cycles for
every value of x10. The dispatch writes 4 to x6, preserves every other register
and leaves memory unchanged (`frame`).

* With x10 equal to 4, execution takes three instructions to reach `0x136c`.
  Including the rejecting ECALL, `stopped_failure` gives failure in six cycles with
  zero compressions. `stopped_piece` supplies the closed segment.
* With x10 equal to 0, execution takes four instructions to reach the miss PC.
  HT2 records a third-stage failure using the byte address at `0x1910`. HT1 records
  a second-stage failure using the byte address and mask at `0x1918`
  and `0x1920`. HT0 goes directly to retry with a first-stage failure.
  `failed` applies [`Live.failed`](../src/SignHistoryRetry.lean) to
  update the history and tape or halt on exhaustion. This takes zero
  further compressions. It requires the pre-visit live scan, the relevant
  saved fields, x2 pointing at the state, the advanced paid count, the
  saved counter if another slot remains, and preservation of the retry
  words and old bitmap up to the result PC.
* Every other value falls through in three instructions. `selected`
  specializes to x10 equal to 1. `path_load` verifies the first path
  instruction at that address, a load of the leaf index into x19.

[SignAttachedLink](../src/SignAttachedLink.lean) checks the call and
return code from the [tree generator](../generators/ht3_image_2752.py).
`save` includes the call and the first two instructions of the tree.
They set x1 to the result PC, set x3 to `0xb2000` and save x1 there.
`epilogue_dispatch` requires x3 and that saved word at the epilogue.
The LD and JALR take two cycles before the dispatch and restore x1
even if intermediate calls changed it. `epilogue_frame` shows that through
the end of the dispatch only x1, x6 and the PC can change.

The tree body must still reach its epilogue with the right status and
saved state. These local proofs end before path traversal and disclosure.
