# Completing the lower root scan

`SignRouteBatchLoop` proves `LowerCall.Batch.run` for the second pass
of HT0, HT1 and HT2 in the signer. The execution starts at the root
combine label. It ends at the caller with x10 equal to 0, 1 or 4.
A selection supplies the child trail and the checked digit bounds.
The saved link, count tables, path data and other words covered by
`LowerCall.Preserved` survive every iteration.

| Requested tree | Combine | Right scan | Offer | Return |
| --- | --- | --- | --- | --- |
| HT0 | `0x3c1c` | `0x3c34` | `0x3d20` | `0x1f74` |
| HT1 | `0x4730` | `0x4748` | `0x4834` | `0x1e10` |
| HT2 | `0x5234` | `0x524c` | `0x5338` | `0x1c88` |

## What is checked

* `SignRouteBatchData` describes the contents of the child pointer
  lists and transports the child links through a callback.
* `SignRouteBatchRows` loads the row bounds, handles empty lists and
  executes the root miss branch when the left cursor is exhausted.
* `SignRouteBatchScan` reads the two child pointers and compares the
  actual labels. A mismatch or a pair seen in the first pass advances
  the right scan. A fresh pair reaches the parent offer. On a decline
  with slots remaining, the restored registers point just past that
  pair, with the same list data.
* `rightWalk` and `leftWalk` terminate by the respective distances
  to the ends of the lists. Each advance adds four bytes without
  wrapping. `pending_search` provides the `LowerCall.Search` interface
  for the root combine and right scan. Search uses zero HASH blocks
  between offers. `run` includes each actual callback and uses at most
  the remaining offer count in HASH blocks.

## Entry conditions

The scan requires x3 equal to `0xb2000`, x4 and x6 equal to `0x92040`,
and `LowerCall.Environment` for the current layer. `Grid` requires the
root's left child at `0x92080`, two bounded four-byte-aligned lists of
pointers to valid records, and consistent reveal links for any pair
from those lists. The snapshot can be the state at combine, as in
`pending`. The construction of the lists, their contents and the
first-pass search remain separate obligations.
