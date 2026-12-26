# From the right child to the lower signer return

The two children of a lower root use heap frames 2 and 3. Batch
mode visits them in reverse order. Frame 3 produces the right list,
then the signer seeks frame 2. Both dispatch at the same `full` PC.

| Tree | Full PC | Seek PC | Capacity per child | Right record base | Right output | Right stop |
| --- | --- | --- | ---: | --- | --- | --- |
| HT0 | `0x3bd0` | `0x3954` | 10,611 | `0x17a858` | `0x220518` | `0x22aae4` |
| HT1 | `0x46e4` | `0x4428` | 9,270 | `0x162f30` | `0x1f3cb0` | `0x1fcd88` |
| HT2 | `0x51e8` | `0x4f2c` | 10,988 | `0x181260` | `0x22cd60` | `0x237910` |

## Installed fields and right list

In `LowerCall.Batch`, the theorems `roots`, `left_static` and
`installed` read the initialized 32-bit fields using
`LowerFrames.Ready.heap`. `Roots.first` and `Roots.last` derive the
record bounds, capacity and the separation of the two allocations.
`InputRight.atRight` constructs the right builder's layout from the
actual layer, the occupied length and the two grandchild counts.
It uses the installed root modulus.

`AtRight.full` executes frame 3, filters its output, and reaches seek
with x4 equal to `0x92080` and x7 equal to one. It proves the bounds
and membership of the resulting list. `Built.move` and `Built.staged`
allow any intervening left-prefix execution preserving the listed
header words, right used count and right pointer array.

## When the left allocation is already full

`AtRight.enter` uses `Waiting` to prove the four-instruction seek
branch and build the left invocation's complete input. It transfers
the actual survivors of frame 3, so the caller supplies neither a
right output list nor a separate execution assumption for the gap.
`InputRight.finish` runs both children, the root comparison loop and
all callbacks through return. The HASH bound is twice the row
capacity plus the offer slots remaining at frame 3.

The caller must reach the right dispatch with its registers and
ports, preserve the specified installed fields through earlier work,
and provide the live counts, end pointers and readable grandchild
records. For the direct four-instruction case the left END equals
its initial LIMIT. The surviving pairs must still carry the reveal
links required by `Linked`, and the caller supplies the return link,
state base and count table in `Environment`. A partially populated
left child still requires the intervening prefix execution.

## Earlier filtered lists

`SignRouteGrandchildren` supplies `FourLists.finish`. It takes the
filtered pointer lists of frames 4 through 7, their live lengths and
the two occupied record counts. Each `Available` list can be obtained
from the corresponding internal `OwnerLoop.Batch` using `available`.
`Available.move` preserves it across subsequent builders that leave
its used word and pointer region alone. `Available.span` then proves
the 32-byte read bounds from list membership.

The remaining connection to `LowerFrames.Ready` requires equality at
the 19 header words in `HeaderWord`. It excludes changing END counters
and the four grandchildren's USED words. Earlier prefix execution, the
entry registers, the surviving reveal links and the environment remain
caller obligations.
