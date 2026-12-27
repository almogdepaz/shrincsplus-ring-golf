# First-pass owner dispatch in the 2,752-byte signer

The owner copies of [seek](TopSeek2752.md) share the mode-zero row
instructions. In `Signer.Scan.Stores.Owner.Lazy`, the
[row layout](../src/SignOwnerLazyRow.lean) uses the owner heap at
`0x101000` with root index 1. It applies at heights four, five and six.

For parent index `j` and STEP `n`, the drawing child has index
`2*j + n%2` and contributes record `n/2`. The other child contributes
`(n+1)/2` partners, using integer division. `Row s j n k` requires
the actual parent fields, mode and root registers, aligned child
lists with enough records between START and END, and a count `k` of
already visited partners within the row. It places no conditions on
the labels. The scan examines only the remaining suffix.

## Executed paths

[Entry](../src/SignOwnerLazyEntry.lean) and
[dispatch](../src/SignOwnerLazyDispatch.lean) use the actual owner
sites, including matched at word offset 90 and full at 150.
For a seek, let `T` be 1 at the root and 6 at a nonfull inner node.

| Path | Input | Ordinary instructions and cycles |
|---|---|---:|
| `full_seek` | Nonroot with END at or above LIMIT | 4 |
| `Parent.descend` | Open parent with CUR zero | T + 12 |
| `Row.resume` | Returning child at offset 18 with its parent link | 16 + scan |
| `Row.restart` | Open seek with CUR at partner k | T + 19 + scan |

[The label load](../src/SignOwnerLazyScan.lean) is included in the
setup costs. For `r` unequal records followed by a match, the scan
costs `4*r + 9`. It saves the next cursor, leaves STEP unchanged
and sets x17 and x18 to the ordered left and right records. For
`r` remaining records with no match, it costs `4*r + 5`, including
an empty suffix. It increments STEP, clears CUR and returns to seek.
Neither branch calls HASH.

[Hit.saved](../src/SignOwnerLazyWalk.lean) checks the row and new
cursor at the matched site. `Hit.ready` derives nonroot pair readiness
from the incoming ports. With an empty matched table supplied,
`Hit.insert_empty` also executes one HASH and the insertion.
`Advanced.descend` runs the next open-parent descent on exhaustion.
The dispatch preserves `OwnerInputs` and the walk frame, including
the saved link, counter and salt.

## Applying the dispatch after visit three

[ThirdDispatch.nodes](../src/SignOwnerLazyFork.lean) derives the
needed parent fields from the [third visit](SignerThirdDispatch.md).
[ThirdFinished.next](../src/SignOwnerLazyNext.lean) runs the next
descent with only the existing retained-storage bound. No extra frame
layout or execution witness is needed here.

| Third visit | Next seek points to | Additional steps | Instructions from third return | Cycles from third return | HASH blocks |
|---|---|---:|---:|---:|---:|
| Owner two | Owner three | 18 | 39 | 39 | 0 |
| Owner zero, unequal labels | Owner one | 18 | 43 | 43 | 0 |
| Owner zero, equal labels | Parent of owners two and three | 39 | 111 | 258 | 1 |

On the last path the new parent record returns to the grandparent.
Its first draw has no partners, so it advances to step one and
selects the right subtree. `AfterThird.path` gives the exact execution
for arbitrary continuation fuel. `AfterThird.run` gives a
`RingRows.Run` and memory agreement from the third return.
`Search.after_third` keeps the 149-block bound from the initial seek.
The remaining draws, intervening calls, and construction of the child
lists at the right full handler are still open.
