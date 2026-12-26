# Attached tree calls and the owner menu

[SignMenuRoute2752](../src/SignMenuRoute2752.lean) defines the boundary
between a lower tree and the path that follows it. The namespace is
`Alias29.U2752.Signer.Scan.Attached.Route`. A `Request` starts at the
first instruction of the tree and includes its link, shifted `treeIndex`,
cursor, and state base. A `Report` ends at the result PC after the
tree has restored its link.

The tree supplies the return status, state base and memory frame.
A selected pair also supplies x17 and x18, its trail, the reveal digits
and preservation of the cursor. The path code is responsible for
advancing that cursor. The digit bounds used by the menu refer to
the decoder bytes at 5120 and 5121, separate from the reveal digits.

The memory predicate `Keep A` includes the retry words, history,
saved counters and pointers, decoded fields and the caller's chosen
additional words `A`. The state after decode serves as the reference
for the decoded fields. The original scan serves as the reference for
the additional words and retry data.

## Starting an attached visit

[SignMenuRoutePath](../src/SignMenuRoutePath.lean) starts
`begin_requests` at `0x13c0`. The caller provides the live scan,
selected coordinate, paid state, saved HT3 child links and the high
memory frame back to the loaded signer. The proof uses the loaded
alphabet, degree caps, menu table and all seven path modulus rows.
The decoder subtracts one from six for each of the following tests
that succeeds.

* The column is below 960.
* The row is below 312.

This establishes the owner height directly. The same tests determine
the two variable path depths. No separate height, coordinate or
cursor-capacity assumptions are needed. The first request at
`0x4d18` follows the decoder and HT3 path in at most 5,833 ordinary
instructions and 6,058 cycles.

[SignMenuRouteFrame](../src/SignMenuRouteFrame.lean) derives the
path inputs from a selected pair and the retained data. An implementation
that stops just before the two return instructions can use
`Report.epilogue`. `Frame.handoff` keeps the original degree bytes,
coordinates, profile, retry data, bitmaps and any other designated
retained words across the path and reveal code. The next request uses
the new cursor, shift and link. The last successful branch reaches
the ring at `0x69cc`.

## Charges and retries

[SignMenuRoutePaid](../src/SignMenuRoutePaid.lean) asks for a
`Calls` proof for the three tree bodies with one fixed HASH answer
function and a budget per tree. The interval for each callback starts
at `treePC` and ends at `resultPC`, so it includes the return jump
exactly once. The post-return code performs no HASH.

* `traverse` starts with the HT2 request. `visit` also includes the
  selected prefix from `0x13c0`. Both accept a continuation for the
  ring and a postcondition for each retry layer.
* `to_ring` and `to_seek` specialize those continuations. The latter
  adds the exact image-based ring price at the decoded height, then
  performs the menu clear and tree setup.
* A result of zero routes through the appropriate history writer
  and retry logic. The projection `P` uses its existing stability
  proof over the caller's words `A`. At exhaustion the execution
  closes. A result of four takes the rejecting branch.

The three tree body contracts remain explicit. The proof checks
the surrounding caller code and discharges the inputs for the ring
and subsequent owner search.

## Retaining scan data into owner search

[SignRingToMenu](../src/SignRingToMenu.lean) proves
`RingRows.to_menu_storage`. In addition to the previous decoded fields
and metadata, it retains words in `RingRows.Storage`. The two low
intervals are `[0x10000,0x44000)` and `[0x48000,0x58000)`. The
remaining interval starts at `0xff6000`. They cover the count cells,
relocated heap and read-only data. The gap between the low intervals
allows the row-2 copy to write up to 512 labels.

[SignMenuParameters2752](../src/SignMenuParameters2752.lean) extends
that frame through the menu clear and the installation of the owner
tree in `Stores.Menu.to_seek_storage`. The original entry points
remain as projections.

[SignMenuRouteSeek](../src/SignMenuRouteSeek.lean) combines both
with the caller's stable memory projection. `Ring.seek_storage` and
`Route.to_seek_storage` require the additional words `A` to lie
in `RingRows.Storage`. On entry to the owner search they retain the
initialized tree, all decoded fields needed by the route, and the
advanced path cursor. `Search.memory` transports the projection from
the live scan. A lower tree miss still follows the retry path.

## Storage across owner tips

[SignOwnerMenuStorage](../src/SignOwnerMenuStorage.lean) extends the
frame to an arbitrary valid owner tip. The terminal label store and
any earlier matched label are bounded by the list in the tip's entry
record. `OwnerMenu.Result.storage` preserves even the label buffer used
by the ring copy. `Result.other` retains the entire cache slice of
each other owner, and `Result.other_price` also checks that the byte
table and the two flags still give the same price for that owner.
`priced_saved` preserves the route state, projection and cursor while
charging the actual price of the call.

## First owner call

[SignMenuRouteFirst](../src/SignMenuRouteFirst.lean) uses
`Search.descend` to run the installed owner tree to the first empty
list. Its `Search.first` charges 49 blocks because both halves of
owner zero start clear. The endpoint `First` includes the exact
`Owner.Resumed` state with the new 32-byte record, the advanced path
cursor and the route's saved data. Each remaining owner still has all
128 flags clear. The interval `[0x2060,0x80000)` agrees with the
initial seek memory, as do all other owner slices.

`Ring.first` starts before the ring and adds its exact price.
`to_first` starts at the paid decoder and preserves the live
projection at the endpoint. The three lower tree contracts and
their individual budgets are the same as for `to_seek_storage`.
Lower misses use their original layer-specific retry logic. The
remaining owner traversal starts at the resume PC.

## Second owner call

`Search.first_trace` retains the first descent, tip entry and menu
result in addition to the original `First` postcondition. The latter
is still available through `Search.first`. The extra states let
[SignMenuRouteSecond](../src/SignMenuRouteSecond.lean) recover the
right sibling from the installed heap and run the
[45 instructions after resume](SignStoreOwner.md#resume-and-second-tip).
The only modified doubleword contains the parent step and cursor.
The saved retry state, scan projection, path cursor and cache flags
all survive.

Owner one starts clear. Its second menu costs another 49 compression
blocks. [SignOwnerPair](../src/SignOwnerPair.lean) checks both list
ends, both zero twin markers, the unchanged first 32-byte record
and the updated parent state at the second resume. `Search.second`
uses 98 blocks of allowance for the two calls. The endpoint `Second`
includes both tip states, both menu results and the intervening
steps. The cache slices from owner two onward and the interval
`[0x2060,0x80000)` still agree with the initial seek memory.

`Ring.second` adds the ring price. `to_second` carries the live
projection and retains the lower-layer retry branches, with the same
three tree contracts and support conditions as `to_first`. The next
partner comparison and any later owner calls remain outside this segment.

## First partner comparison

[SignOwnerComparison](../src/SignOwnerComparison.lean) executes the
next 25 instructions and cycles. The first 16 return to the parent,
compute the partner range and load the second draw's label. The range
covers just the first record. Either outcome takes nine more
instructions and writes only the parent step and cursor doubleword.

* On equal labels the code saves the end of the first list as its
  cursor and keeps step one. Register x17 points to the first record
  and x18 to the second. The matched handler starts at seek plus
  360 bytes, with `TopHash.PairReady`.
* On unequal labels the code clears the cursor, advances to step two
  and returns to seek.

[SignMenuRouteComparison](../src/SignMenuRouteComparison.lean) relates
the labels to the low bytes of the two actual menu root replies.
`Search.compare` and `to_comparison` carry the saved scan state through
both outcomes with the same allowance as the two-call segment.
They stop at the branch destination. The matched hash and the later
seek iterations remain outside the segment.

## First parent insertion

[SignOwnerInnerRows](../src/SignOwnerInnerRows.lean) reads the parent
links and moduli from the internal rows of the setup loop, including
the header of the last internal row.
[SignOwnerFirstTable](../src/SignOwnerFirstTable.lean) recovers the
empty list and proves the table precondition of the
[matched handler](OwnerMatched2752.md) with zero older entries.
The label for this new record uses the grandparent's modulus.
The child labels compared in the previous step use modulus 256.

| Height | First parent record | Grandparent frame | Modulus |
| --- | --- | --- | ---: |
| 4 | `0x2fae90` | `0x101100` | 512 |
| 5 | `0x3a1450` | `0x101200` | 16 |
| 6 | `0x3ced50` | `0x101400` | 16 |

[SignOwnerFirstPacket](../src/SignOwnerFirstPacket.lean) identifies the
eight words of the HASH query. The header is `0x600`, followed by
the decoded tree position, the two root words from each menu call in
owner order and two zero words. For equal labels, the handler charges
one compression and at most 65 ordinary cycles. It stores the result,
child links, reduced label and a zero twin flag, advances the list end
by 32 bytes and resumes from the parent frame.

[SignMenuRoutePair](../src/SignMenuRoutePair.lean) derives this input
from the scan and keeps the original miss at seek with step two.
`Search.firstPair` allows 99 blocks for the two cold calls and the
possible pair hash. The unequal-label branch takes no further steps
after comparison. `Ring.firstPair` adds the ring price and
`to_first_pair` includes the lower calls and their existing retry
branches. The route's saved words, path cursor, memory projection and
remaining cleared slices survive either outcome. Later owner traversal
is still required from these endpoints.

## Next seek after the first pair

[SignOwnerNextSeek](../src/SignOwnerNextSeek.lean) and
[SignMenuAfterPair](../src/SignMenuAfterPair.lean) continue from either
`FirstPair` outcome to the next draw at the owner's seek PC.

* On a miss, the parent has step two and a cleared cursor. It chooses
  its left child in 18 instructions and cycles. Memory stays unchanged.
* On a hit, resuming at the grandparent and checking its first empty
  range takes 21 instructions and cycles. Only the grandparent's step
  and cursor doubleword changes. The next 18 instructions and cycles
  select the right child, one frame past the first parent.

| Height | Seek PC | Miss target in x4 | Hit target in x4 |
| --- | --- | --- | --- |
| 4 | `0x7798` | `0x101400` | `0x101240` |
| 5 | `0x7f7c` | `0x101800` | `0x101440` |
| 6 | `0x87e0` | `0x102000` | `0x101840` |

[SignMenuWalkFrame](../src/SignMenuWalkFrame.lean) checks x2, x3,
the saved return link at `0x100000`, the offer credits at `0x100010`
and every word of `Route.Frame A` from the initial seek. The equalities
compose in both directions. `Search.afterPair` retains this frame,
the path cursor and the still-cleared slices from owner two onward.
Its allowance is the same 99 blocks as `Search.firstPair`.
`to_after_pair` preserves the live projection with the original
lower-tree contracts. Both outcomes stop before the next seek test.
