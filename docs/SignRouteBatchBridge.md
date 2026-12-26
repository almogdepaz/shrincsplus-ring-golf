# Last internal list to lower tree return

`SignRouteBatchBridge` connects the internal list builder to the second
root pass of HT0, HT1 and HT2 in the signer. The final internal frame in
reverse heap order has address `0x92080`. It builds the left child of
the root at `0x92040`. The right child's filtered list must already be
present.

| Requested tree | Last internal `full` | Root combine | Caller return |
| --- | --- | --- | --- |
| HT0 | `0x3bd0` | `0x3c1c` | `0x1f74` |
| HT1 | `0x46e4` | `0x4730` | `0x1e10` |
| HT2 | `0x51e8` | `0x5234` | `0x1c88` |

## Execution and cost

`LowerCall.Batch.Staged.full` starts at the final internal `full` label.
It runs the actual comparisons, reuses existing records, processes
each new insertion with one HASH block, then filters the result and
branches directly to the root combine. The number of blocks is bounded
by the left list's capacity. This part needs no assumption about links
from surviving records to their children.

`finishing_search` extends the root's `LowerCall.Search` to include
that final internal list. `finish` runs through the real return,
including retries. Its bound in HASH blocks is the sum of the left
list capacity and the current offer count. The execution uses the
same answer function throughout.

## Array and memory checks

* `SignRouteBatchLists` follows the allocation indices of both reused
  and appended records in `OwnerLoop.History`. This proves eight-byte
  alignment for the filtered pointers. Every pointer read is a member
  of its actual filtered list.
* `SignRouteMemory` combines two 32-bit reads to recover an aligned
  64-bit word. The memory function is total. A checked store or HASH
  writes only in-range aligned words, so the other keys remain unchanged.
* `SignRouteBatchFrame` transports the right list, offer count, saved
  return PC and protected caller data through the left list builder.

## Remaining inputs

`Staged` takes the internal `HT3.Loop.Input`, the entry PC, control
and root registers, heap separation and the right list's data and
record bounds. `Linked` requires the reveal trail for each pair of
surviving left and right pointers in the resulting memory. The caller
still supplies construction up to this point, the link invariant and
`LowerCall.Environment`. No earlier first-pass search or prior child
list construction is claimed here.
