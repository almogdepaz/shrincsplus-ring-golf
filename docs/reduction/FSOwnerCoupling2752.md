# Fresh owner coupling at 2,752 bytes

This is the paper argument for [Owner count §7](FSOwnerCount2752.md#7-open-input).
Use the physical signer with the entry, storage and control invariants
of that note. Count the owner episode through its own return, before
another scan. Its failure bit means the owner failed to select, with
the episode allowed to run to its decision. For a fuel prefix charge
only work already reached and count a failure transition only if taken.
In particular an external cutoff is not a modeled rejection.

Write π = merkleNodeOf, res = rsd and fix a fresh history and its width w.
There is a joint experiment with the conditional physical law and a
uniform p : Expanded Node Ans w. For the strict request r below, put

    bad = flawed π res p
    ideal = prefixVisit π res r.good r.anyOffer p.1
    F = fails π res r.good r.anyOffer p

Then Pr[bad] ≤ Shortage.bill w.owners. Pointwise off bad,

    second = 0
    W ≤ ideal.work ≤ needed π res r.good p.1
    physical failure ⇒ F = true.

Here W is the first-list and offer work plus second in
[Owner count §5](FSOwnerCount2752.md#5-proposed-lean-interface).
One can use ideal itself as the covering Visit off bad. On bad use
capVisit and the actual second debit with the unconditional bound of
§2 there. F is then true even for a physical success. The physical
outcome in this construction always comes from the original signer.

## 1. Conditioning and the request

Fix the prior transcript, including the setup and the scan up to
owner entry. Refine it by the fixed ring rows through row two, run
in advance if necessary. Include the current position, width and
carry, the program state and the answers read so far. For an adaptive
transcript of positive mass the unread oracle cells remain product
uniform. Indeed fixing all the recorded answers reproduces the same
sequence of queries by induction, so every completion of the other
cells belongs to the same transcript. Fix independent outside coins
as well. The proof below works for each such refinement, so averaging
it recovers the same tape law for a coarser history with fixed w and r.

Freshness here is for the current position's search region, including
its callback. In the history model use
[accessible](../../src/Uniform2754CallsRenew.lean) with an unused
place and the injective position encoding. In detail:

* [fresh_positions](../../src/Uniform2754CallsTree.lean) separates
  all previous owner regions of different positions. This includes
  failed searches. Previously exposed lower tree paths can be shared.
  Their cells are outside this region.
* The ring packets here have low byte 231 and rows 1 and 0,
  disjoint from rows 45 through 2 by the serial. The owner roots
  and higher merges have low byte zero and next byte 5 and 6
  respectively. The HT0 offer has low byte 4, the leaf field and
  tree quotient together recover the position. See
  [Ring trace §3](Uniform2754WorkerThreeRingTrace.md#3-through-the-owner-path-to-the-first-upper-draw),
  [upper_unique](../../src/Uniform2754CallsUpper.lean) and
  [the physical packet region](../../src/Uniform2754CallsPackets.lean).
  Thus advancing the fixed prefix does not reveal a search reply.

This argument requires the unread condition also for any auxiliary
history information. It gives no fresh law after revealing a future
decision or revisiting a used position.

Use the HT0 carry t at entry, the HT0 leaf sibling value reduced modulo CT 0 = 54398.
Take s to be the ranks below NX 0 = 3200990800998976256042389329134010
whose layer-zero unranking passes Screened. By
[ranks_card](../../src/Uniform2752DrawCount.lean) and the
[screen census](../../src/Uniform2752ScreenCensus.lean) this set has
3199870010607987969621066592200204 members. This supplies range,
count and carry of [SRequest](../../src/Uniform2752StrictGate.lean).
The rank test uses the screened set, including its coverage condition.

## 2. Simultaneous sampling of all degrees

Flatten [Expanded](../../src/Uniform2754CallsDegrees.lean) to a
finite array of Ans. Each function contributes one coordinate per
input and products use disjoint unions of indices. In particular
the two occurrences of an identical subtree have separate coordinates.
Let H be the physical table on the unread region and Z an independent
uniform array of this expanded type. Run the signer on H. During
phase zero record a partial matching between physical packets u and
array coordinates v according to §3. Both indices must be known
**before** obtaining H[u]. Stop recording just before the first
unassignable read, reuse of either index, or entry into completion.
Cache hits require no read. A reply that prompts a stop after its
read is included. The actual signer keeps using H even after recording
stops.

Exchange H[u] and Z[v] for every recorded pair, obtaining (H',p).
This is a bijection. From (H',p) replay the recording algorithm,
answering each assignable read from p[v]. By induction the state,
next pair and decision whether to record are identical, since they
depend only on the fixed history and previous recorded replies.
The stopping test never needs the first omitted answer. Undo the same
disjoint exchanges to recover (H,Z). Conversely this inverse on any
output reproduces its recording on forward replay. Thus p is uniform
on the **whole product**, including unused coordinates. Retain the
original H for the physical marginal. There is no claim of independence
between that H and p.

Equivalently, given p and independent uniform residual H', the inverse
constructs H and hence the physical run. This gives a representation
indexed by a uniform tape with extra randomness if needed. By
[expanded_loss](../../src/Uniform2754CallsDegrees.lean) with
share_merkle and bal_rsd, the displayed bad probability follows.
Uniformity of the ordinary tape alone would not justify this step.

## 3. Assignment and agreement before completion

For each owner z and sides α,β in {0,1} use the following assignment.
At a chain of index i and site a, degrees e = 7 down to 1 use
((a,e−1),i) of the corresponding intermediate array. Degree zero
uses the ordinary tape as specified below. A half index is local to
its side and a quarter index is its nonce.

| Physical reply | Expanded coordinate |
|---|---|
| Quarter at row 1, site 4z+2α+β | Quarter array, then tip function at nonce i < 5 |
| Half at row 0, site 2z+α | Half array, then join function at the ordered pair of projected quarter endpoints |
| Owner z, kind 5 | Owner join function at the ordered pair of projected half endpoints |
| Nonroot merge, kind 6 | Function at its heap site and ordered projected child pair |
| HT0 callback | Outer tape function p.1.2 at the ordered projected root input |

The projected endpoint is π of the last raw reply. For a menu chain
the actual label C uses 121 low bits. Compute the projection by
retaining 120 and shifting the residue down one bit. In particular
equality of actual labels implies equal projections by
[coarsen](../../src/Uniform2754CallsChain.lean). Above the menu the
label is already M, the projection. All matching moduli divide 2^120
and use at most nine low bits. The private joins use zero bits.

Fix the resulting p off bad. We prove simultaneous prefix agreement
and absence of an assignment stop by induction up to a putative
first obstruction. The induction assertions are that completed
chain positions have the assigned replies, lists delivered at each
site are prefixes of the corresponding vls, and consumed pairs
follow disc in order. The last assertion includes a possible
unfinished step with its next partner saved. All hold initially.

1. [Lower inputs §3](Uniform2754WorkerThreeLowerInputs.md) gives
   distinct cache records and persistent live bits. Each requested
   miss starts with a degree-seven pair followed by degrees six
   through zero, once each. A quarter pair is distinguished by
   nonce even for identical fixed endpoints. A half pair is
   distinguished by its two quarter indices. Indeed the menu
   pair table lists distinct pairs in the all-true discovery order,
   and Goodn gives distinct projected endpoints within each child
   list. Thus different pairs differ in at least one actual operand.
   For a unary packet at degree e the input at degree e+1 is already
   assigned. Absence of collisions in the corresponding intermediate
   array at this site and degree separates different indices even
   after projection. This also handles the final unary query.
   Site, row and degree are encoded separately. No test of the new
   answer was used.
2. Intermediate array slots are distinct by construction. At degree
   zero the five tip inputs are distinct, and half function inputs
   are distinct by the same ordered-pair argument. The menu prefixes
   for halves of lengths 25, 17, 15 and owner lists of lengths
   616, 274, 211 are the two successive all-true joins of the
   [owner shape](../../src/Uniform2754Owner.lean). Thus private
   endpoints agree in index order even if the caches are consulted
   out of order. The same argument separates kind-5 inputs.
3. At every higher join an even step compares a new left item with
   the old right prefix, an odd step a new right item with the
   enlarged left prefix. Resuming CUR advances to the next partner,
   including after a continuing callback. This is exactly newp
   followed by concatenation in disc, as in
   [the first-pass proof](FSOwnerSecond2752.md). No index pair
   occurs twice. By the child-value nodup clauses of Goodn, no ordered pair of
   projected values occurs twice either. Hence both the tape input
   at that site and the packet are new, also for root offers.
   The site is recovered from the height and index or the separate
   offer header. Each successful assignment establishes the next
   reply equality by the exchange, and taking π proves the next
   list equality. Distinctness is needed within each child only.
4. The same nodup condition on each appended list prevents the full-value
   duplicate flag, so an accepting callback cannot be vetoed by
   x26. See [Selection §§3–5](Uniform2754WorkerThreeSelection.md).
   A first full descent before completion would yield Blocked at
   the root with strictly fewer than 722181 offers, using only
   the prefix assertions proved so far. The symmetric caps and
   Goodn rule this out by [the obstruction lemma](FSOwnerSecond2752.md).
   Thus completion cannot be the first obstruction either.

This proves the induction without requiring agreement beyond a
stopped recording on bad tapes. In particular second is zero off bad.

## 4. Decision and work

Consider the virtual complete episode on the same physical table.
The root offers, up to stopping, are exactly the successive inputs
of lst at the root, by §3. Goodn gives its full length 722181,
equal to the initial offer credit. For each offered reply the low
144 bits are tested with the same carry, range and rank as in
r.anyOffer and r.good. In particular a gate hit outside s consumes
one refusal. The [judge and refusal exit](Uniform2754WorkerThreeUpperInputs.md)
give the following induction invariant after j continuing callbacks.
The remaining credit is 722181−j and the remaining refusal allowance
is 14 minus the stored count. A miss preserves the latter. A refused
hit decreases it by one, returning status four at zero. An accepted
hit selects and terminates, since there is no duplicate. Both
counters start at their stated values and cursor restoration retains
each debit. Thus the decision and number of issued callbacks equal

    outcome π res r.good r.anyOffer p.1

by the recursion [walk](../../src/Uniform2754CallsOffers.lean),
including the cases of exhaustion, fourteenth refusal and acceptance
on the last credit. No additional candidate is sought after the
last credit. Therefore a physical failure implies F. A prefix
cannot have taken a failure exit inconsistent with its continuation.

For work, fix the first component j of that outcome. At a join
asked for t outputs the total child reads are the least s with
disc length at least t, zero for t = 0. Indeed advancing a step
requires exhausting all its matches, while delivery of the last
requested output suspends the step immediately, even when more
partners remain. The future demand at the same node resumes this
step. Summing across suspensions therefore gives one scan for the
total demand. Full supply was proved in §3. By
[scan_eq](../../src/Uniform2754CallsScan.lean) this is tauH, with
child demands ⌈s/2⌉ and ⌊s/2⌋. Apply this recursively starting at j.

At the private joins disc length is ⌊s²/4⌋. As shown in
[Owner count §2](FSOwnerCount2752.md#2-work-on-the-two-lists),
the distinct cache records touched are exactly these child prefixes.
Each quarter or half contributes eight HASH calls for a miss and
none on reuse. The owner output and every ordinary nonroot merge
cost one per new entry. These are precisely the weights in emit,
with the two bottom edge levels weighted eight. Hence the below-root
work fits scanTrace, and the j callbacks fit the j offer indices.
A fuel interruption partway through a fill is covered by its full
slot allocation in the continuation. Fixed rows are separate and
there is no replay cost needed for the selected callback.

Adding second = 0 yields the first work inequality. The second is
[prefix_work](../../src/Uniform2754CallsOffers.lean), which allows
the ideal search to continue past the refusal limit in needed.
Neither this comparison nor the decision comparison conditions the
uniform tape law on success. In particular the probability estimate
for bad is used once, before any such restriction.

## 5. Realization on Table × Ω without an extra factor

For the Coupling interface one can dispense with Z. This matters
when the physical marginal is specified on a particular sample
space. Fix the outside coordinates as in §1. Let U be the full
set of physical packets in searchAt and V the flattened coordinate
set of Expanded. Then |V| ≤ |U|. Here is a static injection used
only to prove the cardinal inequality.

* Map each ordinary pair function at a higher join or the callback
  to [key](../../src/Uniform2754CallsCell.lean) at its channel,
  and each owner function to the corresponding Root packet.
  A Node fits a Label by BitVec.toFin even before restricting to
  the image of π.
* For each half use row zero, its site, degree seven, nonce zero
  and the two labels for its ordinary function. For each quarter
  use row one, its site, degree seven, nonce equal to the tip input
  and both labels zero.
* At each private site put intermediate coordinate ((a,d),i)
  at degree d in 0 through 6, with zero nonce, x = i and y = 0.
  These are indices for counting and need not be issued queries.
  [region](../../src/Uniform2754CallsFamily.lean) allows all these
  operands. The coordinate for the physical degree-seven answer
  can therefore be counted using a degree-six address.

Packet uniqueness and site separation give injectivity. Now record
the same matching as in §2 on the original Table. Adjoin |U|−|V|
dummy output positions to V. Complete the partial matching to a
bijection of indices by pairing the remaining input and output
indices in fixed orders. Permute H by this completed matching and
take the V component as tape. The inverse replays from that
component alone until the predictable stop, computes the identical
completion, then inverts the permutation on all positions. Thus this
map to tape and dummy outputs is bijective even for early stops.
This proves uniformity for every fixed outside assignment, hence
also on Table × Ω with independent Ω. The physical trace and any
later consumers of the table use the original coordinates.

For clarity, the fields on that space are as follows.

| Field | Witness |
|---|---|
| tape, uniform | The V component and the preceding bijection |
| run | Physical count and second, with v = billed π res r.good r.anyOffer tape |
| failed | The physical owner failure bit |
| good | §4 and zero second from §3 |
| fail_le | §4 off bad, the first disjunct of fails on bad |

The bounds on the run fields follow from Owner count §§1–2,
using the sharper prefix allocation of §4 off bad. This constructs
the owner portion of the stage. To compose a pointwise payment
bound, a failure continuation bounded by R^(sibC 0) u and a
success continuation bounded by s give the two stage branches
immediately by physical ≤ v.calls + second and R ≥ 1.
A bound on the *mean* of a later success continuation does not give
that pointwise premise. In that case first average the later
coordinates conditionally, keeping the owner outcome fixed, and
apply the comparison to the resulting conditional payment. The
upper-stage estimate s ≤ upper u is separate from this coupling.
