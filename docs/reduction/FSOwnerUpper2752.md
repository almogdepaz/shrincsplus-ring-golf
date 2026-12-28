# What can be compared pointwise at the fresh owner stage?

For the proposed interfaces in the strict budget stack
(revision `a6b4e54c33`, files
`Uniform2752OwnerCoupling.lean`, `Uniform2752OwnerWire.lean`,
`Uniform2752OwnerWirePlan.lean` and `Uniform2752StrictBudgetExt.lean`),
**StartRun does not require StartCoupled**. It needs (2) below
for every fixed table. RepeatExt has the same averaging convention.
The construction of the table-dependent run and the issue with
the failure bit are in §§5–6.

Use [Owner coupling](FSOwnerCoupling2752.md) for the owner run,
[Owner count](FSOwnerCount2752.md) for the reserve, and
[the strict sheet](../../src/Uniform2752StrictSheet.lean) for prices.

**The raw pointwise comparison fails for a full physical retry after
the three lower builds.** This holds even if the witness may choose
the tape and the owner failure bit arbitrarily on that outcome. The
comparison valid for an owner-first program is pointwise in the owner
draw *after* integrating the upper draws. These are separate issues.
Averaging alone does not justify reversing the physical order.

## 1. A bound on every possible right side

Let R = 2^(16/3744996) and u = Uq(j+1). Write S for strict2752.
Define A_i = S.Sr i · S.zT (i−1) and f_i = S.f i for i = 1,2,3.
Then [upper](../../src/Uniform2752StrictCalls.lean) is

    A₁ (A₂ (A₃ S.zT 3 + f₃ u) + f₂ u) + f₁ u.

The coefficients are nonnegative. For j = 0,…,24 the table gives
20000 < u < 23000, while Uq 26 = 1. At 23000, upper is less
than 1178. In particular for j < 25, any 0 ≤ s ≤ upper u has s < u.

Let X be the exponent of the owner charge before the failure
sibling. The unconditional cap from Owner count §3 gives

    X ≤ row(w.row) + row(8) ≤ 852862 + 804416.

This covers the padded charge including second on bad tapes as
well as the physical owner count. Add 1128 for the failure branch.
Both possible right sides are therefore at most

    R^1658406 · max(u, upper u).                                  (1)

The argument does not use good work, uniformity, fail_le or a
particular strict request. No rearrangement among owner samples can
break this cap.

## 2. Two obstructions to a raw comparison

For [Attempt.pay](../../src/Uniform2754CallsRetry.lean) a retry
with n calls in the attempt costs R^n u. At j < 25 this exceeds
(1) as soon as n > 1658406. In particular take j = 0, so that
u = 20389.625138. The three lower leaf builds have prices

    570411 + 917683 + 570411 = 2058505.

See [All.build and prices](../../src/LowerLeafBridge.lean),
[lower_total](../../src/SignLoadedVisits.lean) and the
[physical launch order](../../generators/sign_image_2752.py)
in attached. The signer builds HT2, HT1 and HT0 successively
before the ring. A completed owner miss takes the retry branch
with all three builds already executed. The single scan call
is outside this comparison. It is enough that the attempt pays
the three builds. No search cost is needed for the contradiction.

For a concrete support argument take any fresh entry reached through
these builds with retry credit left and allow the episode to run to
its exit. The conditional tape in Owner coupling has a positive-mass
unflawed event since its loss bound is below one. This event depends
only on the below-root functions and intermediate arrays. The outer
offer function is independent of them. There is a plain miss reply
since the any-offer mass KH · NX 0 / 2^144 is strictly below one.
The event that all outer replies are plain misses has positive
mass on this finite function space. On the intersection, the
first-pass proof supplies all 722181 offers, no duplicate or
refusal occurs, and exhaustion returns zero to
[the owner retry](Uniform2754WorkerThreeSignerVisit.md#51-miss-and-retry).
Thus even restricting the comparison to good owner tapes does not
remove the offending retry. This argument is conditional on reaching
the stated entry. It does not assume every history reaches it.
An external cutoff with a different payment requires its own analysis.

There is a second, purely arithmetic obstruction if one directly
identifies the charge in [SearchTasks](../../src/SignLoadedVisits.lean)
with one plus attempt.calls. At **every selected** live visit that
premise requires at least 5375270 calls after the scan, since
seek is nonnegative. By [Work.price](../../src/SignVisitLower.lean)
the extra 3316765 includes all three offer allowances. This is a
coarse proof allowance, not a measured execution count. Even with
no retry the raw payment is at least R^5375270. Since

    16 · (5375270 − 1658406) > 15 · 3744996,     2^15 > 23000,

this exceeds (1) at all 26 levels. The same contradiction holds
after averaging if every sample uses this allowance. Hence that
particular allowance must be replaced for a strict charge.

## 3. The comparison available for an owner-first program

For clarity, fix an owner sample x and suppose the abstract
attempt is firstStep with owner calls B(x) ≤ X(x), owner failure
f(x), and, on success, continuation c(x,y). Suppose that y has
its fresh conditional law at this fixed x. Put s = upper u.
The following implication suffices, with E taken only over y:

    E_y pay(c(x,y),u) ≤ s
    ⇒ E_y pay(firstStep(B(x), f(x), c(x,y)),u)
        ≤ if f(x) then R^(X(x)+1128) u else R^X(x) s.             (2)

On failure the integrand is constant. Otherwise use pow_add
to extract R^B(x) and apply the premise. Both branches use
R ≥ 1 and nonnegative prices. This is the shape of
[VisitData.fresh](../../src/Uniform2754CallsSigner.lean), with
strict prices. To use the result with a joint sample for the
owner coupling, keep **all** of x fixed, including any padding
or ancillary owner randomness. On averaging (2) over x the
left side is the original mean by iterated expectation and
the right side is the owner stage. Thus a reduction can use
a nested expectation over a separate path factor or a single
inequality of means. No deterministic bound on each upper
path follows from (2).

For an explicit sufficient premise follow
[Program.run_le](../../src/Uniform2754CallsHypertree.lean)
with the strict rows. At each reached stage i = 1,2,3 and
fixed preceding history, let C_i be its calls, F_i its failure
and d_i the failure sibling cost. Require

    E R^C_i ≤ A_i,
    Pr(F_i) ≤ S.rate i,
    R^(C_i+d_i) ≤ S.zC i · S.sib i on F_i.

The last bound follows from the count and sibling rows when
C_i ≤ row(8+i), with d₁ = 939, d₂ = 1128, d₃ = 0.
For a nonnegative next price v, an upper bound on the conditional
success continuation mean for each current draw, drop the success
indicator in the success term. The conditional stage mean is at
most A_i v + f_i u. Start at the final opening price S.zT 3,
then apply i = 3,2,1. This proves the premise of (2) for every
owner x under those hypotheses, allowing later inputs to depend
on earlier answers. The numerical hypotheses must be for the
strict trees and the correct conditional law.

## 4. Why the order matters

Write L_i(v) = A_i v + f_i u for the upper rows and

    L₀(v) = S.z w.row · (S.Sr 0 · v + S.f 0 · u).

The sheet uses L₀(L₁(L₂(L₃(S.zT 3)))). In the physical order,
even granting the conditional row bounds and the same opening
price, straightforward substitution instead gives
L₃(L₂(L₁(L₀(S.zT 3)))). The success products agree. A retry
term gets multiplied by the success factors of all preceding
rows, so the constants change. At j = 0 the two expressions are

| Width | Sheet order | Reversed composition |
|---:|---:|---:|
| 16 | 15513.447 | 21040.883 |
| 32 | 16329.473 | 22144.908 |
| 64 | 17541.594 | 23784.822 |

These are upper bounds under the stated hypotheses. The larger
one does not prove that the actual mean exceeds the smaller one.
It proves that simply substituting the same row bounds in the
other order is insufficient. A proof for the current signer
needs a sharper direct mean estimate or another accounting
argument relating its charge to the owner-first model. Switching
to (2) only repairs the quantifier for the latter model.

## 5. The stateful visit and the second-list field

Use the RequestOf versions of the indicated source files at the
revision above. Fix q, w, x and r as in StartRun. For t put

    a = relevant w q t
    v(t) = (tally w q (x t) (r t) a).1.

Set run(t).v = v(t), physical to the actual number of owner blocks,
and second to the actual second-list debit, including a pending
miss if charged. All three must be functions of t. In particular
the physical bases x t and strict request r t must be determined
before inspecting the owner region. This is the Unread premise.
If an auxiliary coordinate changes the owner input, fix it first
or prove the same covering visit works across that coordinate.
The equality hv for this choice follows on **every** table from
tally_eq in [StateAgreement](../../src/Uniform2754ImagesStateAgreement.lean)
and the definition of stateAt. This is a billing trace. Its
optional replay can be unused, and its fallback may include
unexecuted slots. It is not a claim of equality between two
chronological lists of instructions.

Here is the proof of accounted for that choice and of the precise
second-list implication needed by stateRun. Run the virtual owner
episode to its first-pass exit using the entry and preservation
facts of [Owner count §§1–2](FSOwnerCount2752.md). Restriction to
a leaves every accessed search packet unchanged by searchAt. The
fixed rows are paid separately and their outputs are in x t.

* Synchronize each join's completed reads with the position in
  [drive](../../src/Uniform2754ImagesStatePull.lean). The remaining
  fuel is twice the child cap minus position. The two buffers are
  the returned child prefixes, and pending is the list of matches
  still to be visited in CUR order. Only the unexamined matching
  partners occur in pending. A physical scan may pass nonmatches
  without any debit. It consumes one match on return, exactly as
  the singleton request in emitOne. If there is none left, the
  next alternating child supplies the next prefix item. This is
  the STEP induction of [Owner second](FSOwnerSecond2752.md)
  with the literal replies instead of a good tape. It does not
  require distinct values. The menus use the same nonce and
  ticket orders by the two all-true joins of ownerMachine.
  The root uses serving, with the same credit and refusal tests.
  Until the first full or the terminal decision, the duplicate
  flag cannot change the emitted sequence. It can affect the
  final decision, discussed below.
* A full child sought in phase zero has supplied its entire cap
  to this parent, which alternates and starts on the left. The
  next child sought after exhausting that supply must be the
  left child at position twice the cap. In particular there is
  no pending match at that point. With zero fuel and an empty
  pending list, drive cannot return a singleton. Thus failure
  of emitOne propagates as none, or the root singleton pattern
  fails directly. Therefore reaching the full transition implies
  bill = none. This argument uses the actual equal sibling caps
  at every join. The private chains themselves are always
  available for a requested owner index below its cap.
* On bill = some ((n,f),k), the same induction counts each
  returned child once at its parent. A nonroot output costs one
  in its parent's position count. The chain fills are counted
  at eight times the half and quarter positions by
  [ownerSpend](../../src/Uniform2754ImagesStateOwnerPrice.lean).
  Repeated lookups hit the same live cache, including when two
  distinct records have equal values. Thus k in
  [bill](../../src/Uniform2754ImagesStateBill.lean) pays the
  below-root work. Its n pays all callback issuances, including
  the last one. No second list was reached. By tally_work and
  the full base trace this gives physical ≤ v(t).calls. A fuel
  prefix is covered by the same complete allocation.
* On bill = none, tally_none pays the full first list and
  722181 callbacks. The two-list bound of Owner count gives
  physical ≤ v(t).calls + second and second ≤ secondCap w.
  The latter holds also in the some case.

For hsec put t = packets h and suppose ¬ exception w q (x t) h.
By new_exception with the zero outside table, the restricted
draw is still outside exception, and restrictPackets gives a.
Apply billGood to this draw. Its conclusion is a **some**
value. The preceding full-transition argument now gives

    ∀ h, ¬ exception w q (x (packets h)) h →
      (run (packets h)).second = 0.

This uses the actual wire exception, without assuming pointwise
equality to flawed for a different coupling.

## 6. The failure projection and old attempts

For the table-conditioned fresh comparison, the last field of
StartRun uses (stateAt … t).2. The proof of hv above is about
the first projection. On a nonexceptional draw the two decisions
agree. Indeed the no-clash and Goodn clauses yield distinct
projected lists via owner_values, the branch induction and bothReady.
No duplicate veto or full is possible, and the strict judge and
serving have identical refusal counters. See
[Owner coupling §§3–4](FSOwnerCoupling2752.md).

On exceptional tables there is a separate issue. In
[serving](../../src/Uniform2754ImagesStateServe.lean), a good
reply returns false for failure immediately. In
[_offer](../../generators/ht3_image_2752.py), phase-zero
acceptance with x26 set returns a miss. The cursor itself does
not rule this out. For example take matching low residues and
left prefix [a,a], right prefix [b,c] with b ≠ c. The first
two root pairs (a,b) can receive a common plain miss and the
third (a,c) an acceptance. At that point the left list has
a duplicate. This illustrates the discrepancy in the transition
rules. On the other branch, none always gives true in stateVisit,
whereas the image may proceed to completion. The price order
between failure and success depends on u. It cannot simply be
assumed in the favorable direction on both branches.

A remedy already supported by the stack is to take fail(t)
from the actual owner decision and apply **physical_charge**
with mass constantly one, instead of fixing the second projection
in stateRun. For the required Physical record copy nonneg,
stable, base and request from stateLaw. Rewrite work using hv.
For loss use the just-proved nonexceptional decision agreement
and stateLaw.loss. Supply hsec ignoring the extra nonzero-mass
premise. This proves the same mean bound with the actual failure
bit. In the plan use the last field of StartRun with fail(t)
and apply ex_prod and ex_le_ex exactly as in start_le_run.
This change does not repair a discrepancy in physical ordering.

For RepeatExt choose the actual width and an unconditional
cover on each table. The simplest run has v = capVisit w and
second equal to the second-pass count. The count proof does
not need freshness. When a uniform cover over auxiliary samples
is needed one can use secondCap w and physical = cost (fixed w)
+ cost (search w) + 722181 + secondCap w. This upper count
satisfies accounted by cap_work. RepeatExt imposes no hv or
hsec. Denote the covering count by B. For an owner-first
attempt the remaining argument is pointwise in the table:

* A failed owner costs at most R^B · S.sib 0 · u by row 12.
* After owner success allow an arbitrary first HT search at
  cost at most row 9. A miss there adds at most 939 and retries.
  On success bound the conditional mean of the last two searches
  by V = A₂(A₃ S.zT 3 + f₃ u) + f₂ u, using §3 at i = 3,2.
  This step requires their conditional bounds even after fixing
  the reused first search. Thus both branches together are
  bounded by R^B · S.zC 1 · (V + S.sib 1 · u).

Adding the two nonnegative bounds gives precisely
R^B · afterOld u. Average only the auxiliary draws at fixed t.
This supplies RepeatExt under the stated order, count and
conditional tail hypotheses. As for the fresh case, it is not
a derivation of that order from the current attached routine.

## 7. Check

    python3 -I -B docs/reduction/scripts/fs_owner_upper.py

The [script](scripts/fs_owner_upper.py) reads the sheet, strict
bridge and lower prices, verifies the power witnesses by integer
comparison, checks the level ranges and caps, and compares the
two affine compositions as rationals. The displayed decimals
are rounded. No kernel or image replay is claimed.
