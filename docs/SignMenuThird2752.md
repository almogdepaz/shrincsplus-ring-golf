# Third owner menu on the first pass

The starting point is the [child seek after the first pair](SignMenuRoute2752.md#next-seek-after-the-first-pair).
The public route theorems are in
`Alias29.U2752.Signer.Scan.Attached.Route`.

## Reach the menu entry

[SignOwnerAllRows](../src/SignOwnerAllRows.lean) derives
`Owner.Installed.nodes` from the allocation trace. Each row supports
indexed reads of every frame, including the left child, parent,
capacity limit, initial list bounds and leaf owner.
[SignOwnerNextFrames](../src/SignOwnerNextFrames.lean) and
[SignMenuNextReady](../src/SignMenuNextReady.lean) carry the required
fields through the first two calls, comparison, optional parent
insertion and child selection.

[SignOwnerNewTip](../src/SignOwnerNewTip.lean) executes the next
nonroot test. Both paths preserve the entire memory.

* A miss returns to owner zero in 6 instructions and cycles. Its
  first record remains in the list, with room for a second.
* A hit first tests the sibling frame in 6 instructions and cycles.
  Its zero step and cursor select the left child in 12 more.
  A final 6 reach owner two with an empty list.

| Height | Menu PC | Owner zero next record | Owner two first record | Resume PC |
| --- | --- | --- | --- | --- |
| 4 | `0x789c` | `0x3a1470` | `0x3b6ed0` | `0x77e0` |
| 5 | `0x8080` | `0x3ced70` | `0x3d8770` | `0x7fc4` |
| 6 | `0x88e4` | `0x3fa270` | `0x401900` | `0x8828` |

[SignMenuRouteNext](../src/SignMenuRouteNext.lean) proves
`AfterPair.nextMenu` with the exact steps and the corresponding
`OwnerMenu.Entry`. `Search.nextMenu` keeps the 99-block allowance from
the initial seek. `to_next_menu` carries this through the attached
route with its original lower-tree call contracts, retry alternatives
and memory projection.

## Execute the third call

[SignMenuRouteThird](../src/SignMenuRouteThird.lean) proves
`NextMenu.priced` with the two half-cache charges at entry plus
one block for the root. Owner two has both flags clear and costs
49 blocks. The revisit of owner zero uses the actual flags.
`Search.third` allows 148 blocks from the initial seek. `to_third`
adds the same ring and lower-tree allowances as before.

[SignMenuThirdReturn](../src/SignMenuThirdReturn.lean) proves the
resume PC, appended record bounds and parent step. Owner zero
resumes under its first parent at step two. Owner two resumes under
the sibling at step zero. If the new record matches an earlier one,
both records have their twin fields set and x26 is one. Otherwise
x26 and the new twin field are zero.

The route retains x2, x3, the saved link, offer credits, path cursor,
scan frame and cleared slots for owners above two. The proof stops
before executing the next parent resume. Completing the first pass
still requires the remaining draws and comparisons.
