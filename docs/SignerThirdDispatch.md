# Parent dispatch after the third owner visit

In the 2,752-byte signing image, the third menu returns to
`TopSeek.loc h.seek 18`. For each of the three owner heights,
[Third.finish](../src/SignMenuThirdDispatch.lean) starts with that
`Third` witness and the retained storage bound. It executes the
parent dispatch and, on a match, the pair insertion. It requires
no separate assumption about the partner, parent table or execution
of this segment.

| Third menu | Parent result | Instructions | Cycles | HASH blocks |
|---|---|---:|---:|---:|
| Owner two, first visit | Sibling parent advances to step 1 at seek | 21 | 21 | 0 |
| Owner zero, unequal labels | Original parent advances to step 3 at seek | 25 | 25 | 0 |
| Owner zero, equal labels | New parent record, return at offset 18 | 72 | 219 | 1 |

[ThirdReturn.dispatch](../src/SignOwnerThirdDraw.lean) follows the
resume, range and scan instructions. The new record is the left draw.
Owner two has an empty partner range. On a revisit to owner zero,
[AfterPair.revisit](../src/SignOwnerThirdRevisit.lean) recovers owner
one's first record and the original unequal labels. The old owner-zero
record can become a twin, but on a match that would imply its label
was equal to owner one's label. This rules out a twin on the insertion
path and establishes `x26 = 0` there.

A match reaches offset 90 after 25 instructions. The
[HASH packet](../src/SignOwnerThirdPacket.lean) contains the header
`0x600`, the decoded tree position, the two root words from owner
zero's second menu, the two from owner one's first menu and two zero
words. The original parent list is empty. Its
[twin scan](../src/SignOwnerEmptyInsert.lean) tests the end once.
Insertion takes 47 instructions and 194 cycles including the HASH.
The stored child pointers, new list end and reduced label refer to
this same request and reply.

`ThirdFinished.path` provides the exact `OwnerLoop.Run` for an
arbitrary fixed HASH and any continuation fuel. `ThirdFinished.run`
also supplies `RingRows.Run` and `OwnerInputs` from the third return.
The result retains the walk link, offer credits, cursor, saved fields,
later owners' clear flags and both [salt words](SignerSaltRoute.md).

`Search.third_dispatch` uses at most 148 blocks through the comparison.
`Search.third_finished` allows 149 including insertion. The
[paid path](../src/SignSaltThirdDispatch.lean) retains the existing
`SaltCalls` assumptions for the selected tree bodies and preserves
the retry outcomes. `Both.after_third` still requires execution and
memory agreement from the new endpoint to the right full handler,
along with that handler's child layout and controls.
