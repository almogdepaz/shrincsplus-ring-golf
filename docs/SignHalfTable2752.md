# Keeping the HT0 count table through the signer scan

[`SignHalfTable2752.lean`](../src/SignHalfTable2752.lean) supplies the
count-table premise of the [HT0 half decoder](SignHalf2752.md) from the
[successful top-tree return](SignSelectedSetup.md).
The namespace below is `Alias29.U2752.Signer`.

## From the selected return to the first paid store

* `Scan.Chosen.run_table` retains the width-54 result of the executable
  [count calls](SignCounts2752.md). This uses `Chosen` and the loader's
  zeroed workspace. It requires no count-table hypothesis.
* `HalfDecode.from_counts` proves that every stored doubleword at
  `0x28200 + 8192*k + 8*j`, for `k ≤ 11` and `j ≤ 435`, has natural value
  `Rank.ways (fun _ : Fin k => 54) j`. The count fits in 64 bits.
* `Scan.Counted.first_of_high` and `Scan.Counted.execute_high` retain the
  memory at and above `0x28000` through the HT3 narrowing stores, seed HASH
  and resume code. `Scan.Chosen.execute_table` carries the resulting
  `Scan.withCounts` invariant to the first live scan in at most 55,507
  instructions and 55,654 cycles, with one HASH.
* `Scan.Live.ht0` extracts the table at any live scan using this invariant.
  The ordinary skip and history-hit paths already carry arbitrary scan
  invariants. `Scan.Paying.ht0` transfers the table through the digest gate,
  coordinate decoding and bitmap tests to PC `0x13c0`.

## Paid work and retries

`HalfDecode.Cell` identifies only the actual row and column addresses.
`HalfDecode.Table.preserve` transports the table across any path preserving
those doublewords. `Scan.Live.failed_table` applies after a paid failure.
The caller must preserve the cells, saved words and bitmaps up to the
failure site and establish the counter, paid-slot and failure-register
facts there. The theorem covers the bitmap writes, retry branch and header
reload, with zero further HASH calls.

`Scan.Chosen.cost_table` is the conditional compression bound with the
stronger scan invariant. It still needs the tree and paid-visit proofs,
the setup allowance and the unit skip fee. The paid proof can now obtain
the HT0 count table from its admission state. It must track the frame
from there to the decoder call and supply a valid rank and arguments.
