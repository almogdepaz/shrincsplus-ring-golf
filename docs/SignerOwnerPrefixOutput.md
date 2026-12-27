# Owner outcomes from the right full handler

The following results are in
`Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix`.

[SignOwnerPrefixVisit](../src/SignOwnerPrefixVisit.lean) starts with
[Both.to_last](../src/SignOwnerPrefixCaller.lean), then runs the last
left batch and scans the actual lists. `Both.reached` preserves the
offer count and the visit memory projection before the root. The
scan retains x2 and that projection on the same run as the
[winning pair](SignerOwnerScanOutput.md).

[SignOwnerPrefixOutput](../src/SignOwnerPrefixOutput.lean) proves
`Both.to_output`. The caller supplies the two-child layout, control
state, owner link and answer function at the right handler. The proof
constructs all later states and uses one answer function throughout.
For initial left occupancy `l.r`, child blocks `n` and offer blocks
`b`, the run charges exactly `n + b`. The proof gives
`l.r + n ≤ 3 * 9667` and
`count(return) + b = count(entry)`.

* A miss takes four instructions to 0x1450, preserving the remaining
  count, prior path data, pending visit and x2.
* A stop takes three instructions to 0x136c and three more cycles to
  a failure HALT with no extra HASH block.
* A selection retains the exact winning query, the offer state and
  the debit just before its last callback. The successful continuation
  uses the records and header supplied before the right child. It
  reads the completed lists with the winning pair or the actual
  offer state, then writes and decodes the same typed signature.
  The zero-block tail costs at most `676 * ownerHeight + 80889`
  cycles. The ordinary cycle cost of reaching the return is existential.

[SignOwnerPrefixPaid](../src/SignOwnerPrefixPaid.lean) proves
`Both.live` for a live paid scan. The placement determines the tree
and the live context supplies control and the HT0 table. On a miss,
`Retry.input` establishes the retry conditions at the actual jump
destination. `RetryInput.resume` invokes the existing `OwnerRetry`
interface there. This updates the history and tape at zero additional
compression cost.

[SignOwnerPrefixFields](../src/SignOwnerPrefixFields.lean) proves
`Selected.packed` for the successful branch. It uses the caller's
saved table, selector bits, earlier records, zero padding and bounds
on the 120 unchanged head fields. Only 24 head positions still need
bounds from the winning opening. They are slots 2 and 3, slots 48
through 68, and slot 138. The caller also supplies valid list and
menu links for that pair and bounds on the 36 sibling values.
The theorem covers conditional execution from the right handler.
Reaching that handler and establishing the remaining link and field
invariants are separate tasks.
