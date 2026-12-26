# From the right batch to the HT3 return

The `Alias29.U2752.HT3.Before` proofs start at full on frame 3, at
`0x15f8` in keygen and `0x5cb8` in the signer. The caller supplies
the [installed fields and dynamic lists](HT3BeforeStatic2752.md)
and one condition on the pending frame 2.

## Two ways to finish seeking

[Closed](../src/HT3BeforeDraw2752.lean) checks only words available
before the right batch. It covers either of these cases.

* Frame 2 already contains 7,183 records. Its END equals LIMIT and
  the seek takes four ordinary instructions.
* Frame 2 has room, CUR is zero and STEP has reached the sum of the
  two completed child lengths. The seek takes 25 ordinary instructions,
  including the join and the check of the child ranges. The proof
  handles both orders selected by the low bit of STEP.

[seek](../src/HT3BeforeSeek2752.lean) derives the destination PC and
preserves memory along both paths. [handoff](../src/HT3BeforeHandoff2752.lean)
executes the whole right batch and this seek on every reply path. The
output includes the filtered pointers and length, exact frame-2
`Loop.Input` and `Last.Context` via `Handoff.inputs`, and the execution
trace. With the original installer heap, `AtTwo.installed` recovers all
of `Last.Installed`. Thus `Handoff.keygen` gives the
[7,186-block estimate](HT3Final2752.md) from that new PC.

## Both batches and keygen completion

[reach](../src/HT3BeforePair2752.lean) continues from the reported
state, retaining the selected pair or exhaustion result and the saved
return address. From frame 3 through the HT3 return there are at most
14,366 one-block calls. For B such calls the cycles equal steps plus
147B. The step bound `limit` adds the two batch budgets, the exact
dispatch count and the root search bound with both lengths at most
7,183. The signer specialization ends at the HT3 return.

[run](../src/HT3BeforeKeygen2752.lean) includes the three final
one-block packets, public-key write and successful keygen HALT given
at least `limit + 98` fuel. With N total blocks the cycles are bounded
by `130N + limit + 17 × 14366 + 95`. The structural price need not fit
the contest cycle budget. `keygen_bound` gives at most **14,369 blocks**
at any fuel, even if execution stops partway through a batch.

`installed_bound` starts at the post-leaf return, runs the actual
installer and states the bound for a later frame-3 full entry satisfying
`Preserved`, `Incoming` and `Closed`. The
[pending read proof](HT3PendingRead2752.md) also covers unfinished
partner scans and new draws on frame 2 under address and count
conditions. The intervening traversal, including the grandchild
batches, remains to be proved. Both bounds count only execution
from that later full entry.
