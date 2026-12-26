# The history check in the one-query signer route

[SignHistoryFilter](../src/SignHistoryFilter.lean) supplies M1 in
[SignImageAgree](../src/SignImageAgree.lean) without changing the
statement of `select_route`. In `Alias29.U2752.Signer.Scan`,
`history_filter` takes `Records inv`, the invariant that identifies the
physical bitmaps with the failure history and bounds the coordinates
table. The result is `HistoryFilter entry h mark inv (AtPaid entry h mark inv)`.

From the jump target at `0x1378`, the actual
[coordinates and bitmap code](../src/SignHistoryPath.lean) decides
which branch is possible. Both continuations have empty query traces.

* A blocked place goes through `0x1220`. The seven-instruction restore
  returns to the next live scan with the reply recorded and no paid
  slot consumed.
* An unblocked place reaches `0x13c0`. The `AtPaid` predicate retains
  the originating live state, salt position, answer and successful
  selection. Its `Paying` witness includes the bitmap addresses in x18
  and x19, mask in x20 and decoder arguments.

`Live.select_recorded` applies this to `records_recorded`. Starting
from a live scan with the concrete invariant, either outcome has
exactly the one `SaltWire.index` query and costs one block. As in
`select_route`, the result requires another salt after the current one.
The final-salt case and the paid continuation past the stores are
outside this theorem.
