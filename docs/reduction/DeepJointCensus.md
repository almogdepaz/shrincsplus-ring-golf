# Counting centers in the high-load prefix

Paper proof of [Guard §2 (3)](Uniform2754WorkerThreeGuard.md) for
[Large §4](Uniform2754WorkerThreeLarge.md), at main `fbd8b2d9f312`.
The proof works for any positive load and 12 ≤ j < 44. The numerical
check uses the actual 2,752-byte loads 29 through 45 and dates 36
through 43. It independently evaluates the last transition. There is
no selector and no transfer from one load to another.

## 1. Statement

Use the namespace and opens of [Bound](../../src/Uniform2754LatePrefixBound.lean)
and open Prefix. All averages are finite uniform averages. Define the
following rational quantities, with classical decidability for the
filters. Here c ranges over natural numbers. The minimum in the
terminal payoff makes the marginal identity valid for arbitrary
lists of states. It leaves every actual center count unchanged.

```lean
def jointMass (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44)
    (c : ℕ) (p : Profile) : ℚ :=
  avg (fun x : Ticket =>
    ∑ H ∈ (regions k hn hj x).filter (fun H =>
      regionLabel k hn hj x H = p ∧
      (representative k hn hj x H).C.card = c),
      regionWeight k hn hj x H)

def jointEnd (r : Row) (c : ℕ) (p : Profile) (s : State) : ℚ :=
  if min r.lanes s.center = c then terminal r p.recent p.high p.mid s else 0

def jointNumerator (k : Fin 3) (n j c : ℕ) (p : Profile) : ℚ :=
  let r := rowFor k n j
  value (jointEnd r c p) (layers rankPrice r (j+1))

theorem joint_census (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44)
    (lo : 12 ≤ j) (c : ℕ) (p : Profile) :
    jointMass k hn hj c p ≤ jointNumerator k n j c p / 2^256
```

There is no unit cap in either definition. The target application
multiplies both sides by W, which already contains the cap. The
unpruned numerator is integer valued because layers use natural
weights and jointEnd is an indicator.

Two useful consequences are

```lean
Load.unitCap k * (∑ c ∈ range (n+1), jointMass k hn hj c p) = census k hn hj p
(∑ c ∈ range (n+1), jointNumerator k n j c p) =
  (numerator rankPrice (rowFor k n j) p.recent p.high p.mid : ℚ)
```

For the first, commute the sum with the average, expand both filters
and sum over c first. Each representative has C ⊆ Fin n, hence its
cardinality occurs exactly once. For the second use list induction
and [value_cons](../../src/Uniform2754LatePrefixFoldLaw.lean).
Exactly one c equals min n s.center. The resulting sum is value
of terminal, equal to the right side by value_terminal with initial
accumulator zero. These identities alone would allow mass to move
between center counts. The pointwise proof follows.

## 2. Restricting the fee before averaging

Fix k, n, j, c and p. For each trace b, target route r and helper
routes u let Q = [offer](../../src/Uniform2754LatePrefixTraceCensus.lean)
k p b r u. Form Qc by replacing Q.fee with Q.fee if Q.label.C.card
equals c and zero otherwise. In particular Qc.label and Qc.tests
are unchanged. Write offerC for this family and set

    q b x y = (offerC b x.1 (fun i => (y i).1)).price.

All fees are nonnegative by offer_nn. The functions pay and price
of [TraceQuote](../../src/Uniform2754LatePrefixTrace.lean) are linear
in the fee for fixed tests. Therefore q is either zero or the
original tariff, and is nonnegative by tariff_nn. The filter uses
only routes, so traceAverage applies to offerC as stated.

We claim

    jointMass k hn hj c p ≤ avg (fun x => avg (fun y => ∑ b, q b x y)).   (1)

For fixed x use [bucketSum](../../src/Uniform2754LatePrefixCover.lean)
on the exact filtered set in jointMass. For fixed y this leaves
the sum of (regionPat k hn hj x H).cost over its members H with H y.
Apply traceBound to this set, the full trace set, labels regionPat,
decoded labels Qc.label and charges Qc.pay x y.

* Two such H with the same pattern agree by region_eq, since both
  contain y and both belong to regions. This is the only injectivity
  needed. Overlap of histories is allowed.
* Every charge is nonnegative by the fee sign and the indicator.
* For H in the set put v = representative k hn hj x H. By builtFrom
  there is a bucket generating v. By represents, y satisfies history
  v.H. By regionLabel_pat, the first filter conjunct gives
  (patOf v).label j = p. Apply the **existing** offer_covers to these
  data. It returns a trace b with Q.label = patOf v and adequate pay.
  The theorem [patOf_C_eq](../../src/Uniform2754LateSurvivalCensusPattern.lean)
  gives Q.label.C = v.C. The second filter conjunct now gives
  Qc.fee = Q.fee on this trace, so its pay is unchanged.

This proves the required inequality for each y. Average over y and x,
then use traceAverage and trace_on_tickets to obtain (1).
In particular offerC need not cover every region of profile p.
Using Covers.census_le directly on offerC would require precisely
that stronger claim. Only its bucket argument is used here.

## 3. The terminal frame

Put R = rowFor k n j and f = jointEnd R c p. For every frame u with
Coherent k q (j+1) u we have

    (Frame.node q (j+1) u).charge ≤ Frame.allowance u f.                 (2)

By [Frame.finish](../../src/Uniform2754LatePrefixFrame.lean) and
the definition of Node.cap, it suffices, on u.P x and history u.H y,
to bound q u.prefixTrace x y by u.factor · f u.state. If q is zero,
use nonnegativity of the factor from validFrame and f ≥ 0.

Otherwise the restricted price is positive. Thus the original
tariff is positive and equal to it. The offer label is decode k x y
u.prefixTrace because decoding uses only the routes, the same
definitional equality used by [tariff_pos](../../src/Uniform2754LatePrefixTariff.lean).
In particular the decoded C has cardinality c. The sample with x,
y and u.prefixTrace hits the restricted frame by positivity, the
two history conditions and reflexivity of agreement. Extract
localFacts from its validFrame as in [valid_done](../../src/Uniform2754LatePrefixFirstFrame.lean).
Writing tr = u.prefixTrace, the equalities are

    u.state.center = (active k x y tr (j+1)).card
                   = (decode k x y tr).C.card = c.

The first is [Core.center](../../src/Uniform2754LatePrefixCore.lean),
the second [decoded_C](../../src/Uniform2754LatePrefixLanes.lean).
Since c ≤ n, f u.state reduces to terminal at p. Rewrite u.factor
by localFacts.paid and apply the original
[terminal_price](../../src/Uniform2754LatePrefixTerminal.lean)
to lo, the core, recorded flags, discounts and positive original
tariff. This proves (2) without treating coherence for q as
coherence for a larger tariff.

## 4. Propagation through arbitrary nonnegative continuations

Define F(j+1) = f and F(t) = step rankPrice R t (F(t+1)) for t ≤ j.
Backward induction using step_nn gives nonnegativity. We prove for
each t ≤ j+1 and each Coherent k q t u,

    (Frame.node q t u).charge ≤ Frame.allowance u (F(t)).                (3)

The terminal case is (2). For the step, SoundTrace k q follows
from positivity implying positivity of the original tariff and the
legality conjunct of tariff_pos. Apply
[frame_step](../../src/Uniform2754LatePrefixFrameStep.lean) to this
fact, hj, t ≤ j and coherence. Its child list L covers every
positive completion. Frame.cover bounds the charge by the sum of
child charges since q is nonnegative. All children are coherent,
so (3) at t+1 bounds that sum by their allowances at F(t+1).
The final clause of frame_step accepts **any** nonnegative function.
Using F(t+1) gives exactly (3) at t, even for the empty list.

Take u = Frame.first k o S for each owner o and owner set S.
Initial coherence is initial_coherent with q. Frame.first_node and
the unit initial factor turn (3) into the premise of
[box_root](../../src/Uniform2754LatePrefixBox.lean) for the bill
B x y = ∑ b, q b x y. Thus the right side of (1) is at most
root R (F 0). By [root_bound](../../src/Uniform2754LatePrefixBackward.lean)
and (Event.limits k).1 this is at most value (F 0) (initial R)
divided by 2^256.

Finally for each entry v at layer t, step_bound gives

    v.2 · F(t) v.1 ≤ value (F(t+1)) (edges rankPrice R t v).

Here v.2 is cast to ℚ. Sum by value_edges, then rewrite by
value_collect. This bounds the value at layer t by that at layer
t+1. Iterating from zero to j+1 gives jointNumerator by definition.
Combining with (1) proves joint_census. This direct induction avoids
specializing Frame.Proof.done or RouteLaw.finish, both of which
fix the original terminal function.

## 5. What a pruned table must supply

For the actual grid put M = jointMass k hn hj, N = jointNumerator k n j
and let Y denote retained integer masses cast to ℚ. All three have
arguments c then p. For compactness write Σ for the double sum over
range (n+1) and grid n. A sufficient budget hypothesis is

    Σ max (N c p - Y c p) 0 ≤ 2 * E₀.                                  (4)

Given any K : ℕ → Profile → ℚ and Kstar : ℚ with 0 ≤ K c p ≤ Kstar on
this domain and 0 ≤ Kstar, we obtain

    Σ M c p * K c p ≤ (Σ Y c p * K c p + 2 * E₀ * Kstar) / 2^256.       (5)

Indeed multiply joint_census by K c p, then bound
(N c p − Y c p) K c p by max(N c p − Y c p,0) Kstar. Sum and
use (4). The same proof permits a different Kstar at each degree
outside this double sum. This is the use in Guard (7). For the
additional degree moments, sum the missing masses over c first.
The positive part of a sum is bounded by the sum of positive parts.
The marginal identity in §1 then gives the hypothesis of
[prefix_fold_row](../../src/Uniform2752PrefixFoldMoments.lean).

Here is why the [Prefix fold §5](Uniform2754WorkerThreePrefixFold.md)
loss proof applies to (4). Work before the terminal filter. The two
layer recurrences differ only by deletions at the input of a date.
The index c has no effect on these layers. For each key the outgoing
integer edge weight is a ceiling of a nonnegative multiple of the
incoming weight. Hence pruning can only decrease it. Apply the
weighted difference estimate of that section, with the same
threshold and discarded amounts, through the last edge. It gives
a sum of missing terminal weights at most E₀, since the state
weight 1+4·pending is at least one. A terminal state contributes
to only one c. In [compatible](../../src/Uniform2754LatePrefixFold.lean)
recent is fixed. When j is divisible by four, high is fixed and
mid has at most two choices. Otherwise mid is zero and the two
endpoints for high differ by at most one, including after clipping
to recent. A missing unit therefore adds at most two to the joint
sum. This proves (4) conditional on the prefix loss estimate. The
unpruned theorem §§1–4 needs no cutoff or loss hypothesis.

## 6. Independent final calculation

Run from the repository root with Python 3.11+, C++17 and Boost
headers, as for the [prefix driver](scripts/Uniform2754WorkerThreePrefixFold.py).

```sh
python3 -I -B docs/reduction/scripts/deep_joint_census.py
```

The [checker](scripts/deep_joint_census.py) shares the input weights,
cutoff choices, initial layers, transitions before date j and rank
oracle with the public driver. It replaces the entire date-j
transition, collection key and profile emission. It does not use
the public final transition to compute a second copy of its answer.
The comparison is against the committed digest of the joint
transcript in Large §5, including the per-date discarded masses.

To derive the independent transition, write k here for the incoming
center count, a for the recent count, w for the retained weight and
f for the flags before the last date. A packed state has 0 ≤ k ≤ a ≤ n
and at most k active marks. In [edges](../../src/Uniform2754LatePrefixFold.lean)
the last date requires the chosen active count plus the surviving
anonymous count to equal k. Each must be maximal. Thus there is one
choice, with binomial factor one. No activation is allowed, and
every mode uses the old test. For k ≤ 3 append the last bit to the
active masks and supply that bit alone for each unmarked center.
For k > 3 keep the existing masks. Include retired masks in either
case. Sorting leaves the products in [rankCount](../../src/Uniform2754LatePrefixQuote.lean)
unchanged. Denote the resulting rank numerator by P. At the last date
the flag is 8 and the closing denominator is 2^(k+50). Define

    R(d) = ⌈w · P · d / 2^(k+50)⌉.

Without a pending pair put R(4) at center k. With a pending pair put
R(3)+R(1) at k and R(1) at k+1 if bit 8 was clear. If set, use
R(12)+R(3) at k and R(3) at k+1. Round separately **before** adding.
A pending pair implies k+2 ≤ a, so neither output needs clipping.
Set bit 8 on the output if the input had a center or a pending pair.
All other flags and a remain unchanged. Group by (a,center,flags)
after rounding. All remaining state fields are invisible to jointEnd.

The Python pass tests the eight (high,mid) pairs for every such key
against the Lean inequalities. It bounds the outgoing sum between
one and two times the incoming sum to this filter and checks equality
of the projected vector with the sum over c. The layout for the
digest is 8·(a+(n+1)c)+2·high+mid. This calculation checks the new
arithmetic at the actual cutoff. It does not numerically enumerate
the ticket space or verify the earlier transitions independently.

All 408 rows passed. In increasing (n, width index, j) order the
independently closed transcript has SHA-256
`99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a`,
matching Large §5. This is evidence for the terminal implementation.
The paper theorem and the translation of the pruned fold remain to
be checked in Lean.
