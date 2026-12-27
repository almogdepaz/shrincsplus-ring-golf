# Owner offers during a paid visit

[SignOwnerOfferFrame](../src/SignOwnerOfferFrame.lean) connects the
loaded visit to an owner offer. `VisitData.offer_ready` transports
the state base, control pointer, saved link, decoded fields, counters,
bitmaps, and additional scan data along the preceding search. The
owner draw uses the existing width-54 table in `VisitData.Data`.
Its scratch area and refusal counter are disjoint from the stored
counts, saved HT3 heap and high data. `Issued.fewer` proves that
the 32-bit offer count decreases by one without wrapping.

## One offer

[SignOwnerOfferRoute](../src/SignOwnerOfferRoute.lean) runs
`VisitData.OfferReady.dispatch` from the actual offer instruction.
The identity of the tree is checked by the return link for the
decoded height. Child bounds are required only with credit available.

| Condition | HASH blocks | Continuing result |
| --- | ---: | --- |
| No remaining credit | 0 | Owner retry |
| Last offer declined | 1 | Owner retry |
| First-pass twins veto a selection | 1 | Owner retry |
| Declined with remaining credit | 1 | Resume search |
| Selected without a veto | 1 | Opening handoff |
| Screen requests a stop | 1 | Execution closes |

A retry may also close at exhaustion. A continuing retry records
`(p,.owner)` and the current digest on the tape. Each `Declined`
case retains its charged path and the actual reason for the miss.
`Issued.finish` and `Declined.finish` apply directly to results
already reached by a preceding traversal.

## Repeated offers

[SignOwnerOfferLoop](../src/SignOwnerOfferLoop.lean) bounds repeated
callbacks using the remaining count at the start of each search.
`VisitData.OwnerLoop.Search` supplies a path to the next offer or
miss and accounts for all work between offers. This includes any
menu and combine calls. It also establishes that the work leaves
the count intact and reestablishes the chosen search invariant on
a resume. `loop` adds the remaining offer count to the search budget.
Each resume consumes one credit, so no independent bound on the
number of resumes is needed.

The continuing endpoint is either a fresh scan after an owner retry
or the actual selected response, including its child pointers, at
the opening handoff. The inter-offer search and successful opening
remain separate obligations.

## Second-pass root scan

[SignOwnerBatchLoop](../src/SignOwnerBatchLoop.lean) discharges the
inter-offer search for the root's second pass. Starting at a
`Batch.Ready` cursor, the checked scan preserves the count and all
memory while looking for a candidate or taking the miss branch.
A declined offer with credit left restores a valid scan cursor.
`OwnerLoop.batch` therefore needs only the current number of offers
as its block allowance. The first-pass search and transitions into
a valid second-pass cursor remain separate.
