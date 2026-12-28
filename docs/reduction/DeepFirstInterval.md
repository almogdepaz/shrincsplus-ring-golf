# The early First row with two-sided forward rounding

This paper argument supplies he of [large_note](../../src/Uniform2752LargeCut.lean)
at 2,752 bytes. It uses the actual loads and the ticket law of
[Large](Uniform2754WorkerThreeLarge.md). Source checkpoint `b03bb2cdf25e`.
The point of the forward calculation is to measure a positive
quantity directly, including the choice of exit bracket. The directed
backward calculation in [First](Uniform2754WorkerThreeEarlyFirst.md)
estimates the same quantity by subtracting nested sums.

## 1. Hypothesis and the event shared with hm

In the namespace of LargeCut the premise is

```lean
A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop

he : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
  2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
    ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
    ≤ 390492639
```

Fix q = i+1 between 29 and 45, k : Fin 3, u = 16·2^k.val and B=2048.
Use the actual positions of the target and all q labelled helpers.
A center is a helper at the target at that date. An arrival is a
helper off target at turn t and on target at t+1. A k q requires

* at most 33 centers initially, 18 at date four and 12 at each
  of dates 8,12,…,44,
* at most 14 arrivals over the four turns in each of the eleven
  blocks, including every compulsory arrival.

Take True outside this range. These are counts on the draw, before
choosing a first date or witnesses. Write S for

    C(q,34)/u^34 + C(q,19)/(16u)^19
      + 10 C(q,13)/B^13 + 11 C(q,15)/1024^15.

Then `prob q (fun a r => ¬ A k q a r) ≤ S`. Indeed for each fixed
target the helpers are independent. The owner and s turns are
uniform in an interval of length u·2^s before reduction modulo
2049. Thus the first two center probabilities are 1/u and 1/(16u).
From date eight each is at most 1/B, since the interval length is
a multiple of B. Arrival requires the other parent and one specified
bit. At an unsupported date that parent cannot occur. Otherwise
the same interval bound applies and four choices give probability
at most 1/1024 per block. A helper cannot arrive twice in a block,
since after an exit at displacement ±1 its displacement stays
nonzero and small for all remaining turns. Apply a union bound
to subsets of labels at each date or block. This proves the
unrestricted spill estimate before any regularity requirement.

We must now bound only the sum over j of the events with A. Merely
bounding the early union by S plus a remainder would leave open how
to pay exceptional histories outside that union. In the construction
below A is imposed directly and the spill is added once at the end.

## 2. A positive charge for the first sibling

Fix a first slot j. Use the product equivalence of
[ContactsDraw](../../src/Alias29ContactsDraw.lean). A center resolves
by turning away or by following with rank at least the target's.
With the notation D,O,X of [Sites §2](Uniform2754WorkerThreeEarlySites.md),
an earlier unresolved slot needs D or O. Otherwise Claim 1 there
excludes both Direct and Immediate, contrary to First. At j a
resolving center is impossible. Use firstFrame, orienting the
target to the right of the sibling. Reflection preserves the bit
law for the target suffix. Apply owner support tests before
reflection.

An occupied marker at age i and position x, 0 ≤ x ≤ 2^i, is at
coordinate 1024+x relative to the advanced sibling origin. Its
depth-nine interval is [(2x−1)2^(8−i),(2x+1)2^(8−i)) clipped to
[0,512). Choose an inclusion-minimal set S₀ of occupied ages 0…5
preserving their union. Its endpoints increase strictly in spatial
order and the start of each third interval is strictly past the
end of the first of the three. These tests characterize private
cells of all the intervals. Both age-zero endpoints would imply
Immediate. Thus the enumeration of First §3 includes S₀. Summing
over all such sets is safe even if a representation is nonunique.

Let G be the remaining cells and R their count. Let X₀ be the
subset covered by ages 6…8. Every other cell of G is open by
[firstCone](../../src/Alias29ContactsDeepSplit.lean). For
h = 2,…,6 the set of images of G after h doublings with all bit
suffixes has cardinality M_h(G). A path from an open cell either
ends joined, or encounters a sent site. A send at step l has at
most 2^(h−l) descendants and there are at most q sends per step.
Taking the union, even with coincident images, gives

    M_h(G) ≤ 2^h |X₀| + K_(j+10+h) + q(2^h−1).

Here K is the known-site cap of Sites §2. For he all these dates
are ≤ 41. Maximize the last two terms over j=0,…,25 to obtain
C_h(q) of First. At h=2 there are exactly 4R images. Use either
this special case or the stronger maximum of the five rounded-up
lower bounds on |X₀|, according to the final-set partition of
First §4.

Remove both endpoints at each small age. At either end their
intervals nest and have union length at most four, lost only when
the corresponding large endpoint was absent. Subtract four per
absent end to obtain the requirement c. For each remaining small
site write w for its length inside G. Each is at most eight,
their total over the three ages is at most 3R and the occupied
weight is at least c. For l chosen with l=0 or c>8(l−1), the
sum over ordered distinct occupied l-tuples of

    ∏_(d=0,…,l−1) w_(d+1)/(c−8d)

is at least one. After d choices the remaining weight is at
least the next denominator. Backward induction proves the claim,
including the empty product. The choice of l is made from prices
and interval data alone. All these markers use distinct labels
by [injectiveMarks](../../src/Alias29ContactsMarkDistinct.lean).
Discard sets requiring more than q distinct labels. The three
complete triples are counted separately. They use the central
age-one interval and endpoint ages (0,1),(1,0),(1,1). They
require j+2 at least the first supported date 7,6,5 respectively
at widths 16,32,64.

## 3. Simultaneous charges and the single modification

The following details connect this cover to the physical schedules
of First Lemmas 1a, 2 and 4. In a block record every center run and
every arrival. At each other unresolved slot use its required
positive monomial, except for the free case below. Order additional
arrivals with reciprocal factorial weight, and similarly order the
at most four chosen noncenter guard witnesses. Each actual set has
exactly that many permutations. Multiply by the positive first
charge of §2. On each retained draw the sum of these records is at
least one. Relaxing exclusions of unrequested contacts from now on
only increases this sum.

At age i the other simultaneous contacts in the first frame have
columns between 2^i and 2^(i+1). Only the near endpoint x=2^i
can be shared. The large near intervals nest, so there is at most
one such selected endpoint. If present let z be its age. The first
one in the next z+1 oriented target bits, at position f numbered
from one, gives the only slot j+f whose requirement may be shared.
Indeed the later X interval is the exterior quarter opposite the
target bit, so it contains the boundary only for initial zeros up
to that one. The last two possibilities are O and D. See the
coordinate calculation of First Lemma 1a. Give this slot cost one
even when unresolved, preserving its actual rank mask. If all bits
are zero the site is an arrival parent. Charge its next bit once,
either as an immediate exit or as a compulsory arrival. Other
arrivals there remain additional distinct labels. The weights are
2^−f and twice 2^(−z−2), respectively, summing to one. They apply
because the price for a fixed z bounds all target paths before
averaging the suffix. There is no conditioning on the choice of
the near site. With no near endpoint there is no modification.

At fixed contacts and run requirements sort prescriptions by date.
For a fresh off-center label remove the target owner's interval from
the u-owner interval. At supported dates the sum of basic prices,
in units of 1/B, is at most

    L_s = max(q, q B (⌈u·2^s/2049⌉−⌊2^s/2049⌋) / ((u−1)2^s)).

Each released label has basic price at most one, because at lag
≥ 11 the residue bound is 1/B and at shorter lag we split off
the positive excess. Thus exclusion of d specified labels leaves
at most L_s−d. At a first site exclude the earlier first labels.
At the l+1st additional arrival exclude the c₀ entering centers
and l earlier additional arrivals of this block. These labels are
distinct and cannot reenter. Take no further deduction for a
compulsory start, even when it is distinct. This avoids counting
an unavailable label twice.

As in Sites §4, the excess from a previous D,O,X or first site at
positive lag d ≤ 10 is at most (2^(11−d)−1)/B on its reachable
interval and zero elsewhere. Store it as an edge from that last
record. Each site has at most one predecessor and one successor.
Induct backward over fixed matching assignments uniformly over
feasible prefixes. A head's label is fixed by its predecessor.
At a nonhead sum the basic charge over the remaining labels and
add the eligible exit allowances. The suffix bound is uniform in
the choice. This argument permits a head to be a subsequent donor.
A run exit at displacement one can have excess at an ordinary
site only at lag ten, and at the guard only at lags nine or ten.
The compulsory immediate exit is separate from the block exits.
It adds at most one at relative lags 12…13 for triples and 12…17
otherwise. At j ≤ 25 even the latest such exit has guard lag ≥ 12.

No ordinary edge from root t lands before t+10 by the nine-turn
separation of Sites §4. All sites of an early root occur by t+9.
Consequently eliminating roots in increasing order as in
[Sweep Lemma 1](Uniform2754WorkerThreeEarlySweep.md) leaves the
next root without incoming edges in the residual matching. Earlier
donors have already augmented the basic prices of all residual
nonheads, preserving the label deductions above. For each fixed
set of outgoing heads one must bound the acquisition cost of
the root together with the excesses of those heads. Only after
that bound may the individual destination increments be added.

## 4. Bounding a prescribed set of outgoing heads

At the first root write m = |S₀| and let r be the ceiling of the
largest full site numerator through age eight, or through age one
on triples. For m large and l small contacts their acquisition
cost, including the ordered small-list coefficients, is bounded by

    P = (r)_(m+l) B^(−m−l) · (3R)^l / ∏_(d<l)(c−8d).

Here the falling product uses the first-site exclusion, and the
last factor is one at l=0. Divide the donors as in First §4.

* Direct donors are the endpoints and interior ages one and two.
  At an endpoint apply the discount of First §4 and increase P
  by its reciprocal. There is at most one outgoing edge per
  endpoint, so this covers every possible edge set. Now drop
  distinctness for the direct donors. At a head with relative
  date n the sum of discounted excess numerators is at most d_n
  from the direct subset enumeration. The triple alternative uses
  no discount and only direct donors.
* For remaining donors, the fixed-age excess summed over interior
  sites of age a is at most (2^(a+1)−1)ρ_n. Assign an allowance
  26ρ_n per head. For b heads using the small list the injection
  count is (l)_b. At a prescribed position, the sum of w times
  the excess over ages 6…8 is at most 3·1024ρ_n. Compared with
  the 3R bound in P this costs a multiplier
  (l)_b (1024/(26R))^b after dividing by the allowances.
  Use one at b=0. If R=0 only l=0 is needed.
* For i heads using large interior sites, erase the assigned
  sites, keeping their order by named head. This preserves endpoint
  ages and the earliest age capped at two. Each erased site had
  a private four-cell unit. If the remnant gap has g′ such units
  and erased lengths total D, the final gap g is at least
  max(0,g′−D). The age multiplicities cost the coefficients of
  (15 X^16+31 X^8+63 X^4)^i / 26^i. For final m ≤ 5 and g ≤ 36
  use the maximum of the actual admissible completion prices at
  each fixed remnant and erased age multiset, excluding the three
  complete triples. This preserves the stronger gap image test.
  Else use the maximum over the allowed gap range with the simpler
  test. When i=0 the gap is exact. A remnant and the sites of the
  named heads recover the full set and assignment. Thus independent
  summation over erased positions after taking the maximum incurs
  no further factor for the number of completions.

For fixed i+b choose the i heads in C(i+b,i) ways and sum over
i and all remnants. Take a maximum over i+b for each near age.
Expanding the direct versus remaining alternatives gives exactly
the upper form H_z times the product of (d_n+26ρ_n)/B over heads.
This is the charge of [Sieve](scripts/Uniform2754WorkerThreeEarlySieve.py)
with the specified support cut. On triples use just d_n/B. In
particular the maximum over numbers of remaining heads is inside
a uniform upper bound for each specified head set. No independence
of the physical hits is used.

For t<j use just the supported D,O singleton prices. If m₀ of
the two dates are supported, m₀ times their maximum covers both,
and the selected factor 1/m₀ covers either. Use zero when there
are none. For j<t≤35 apply First Lemmas 3, 3a and 7. In detail,
thin the occupied intervals to those maximal by containment.
For lengths 128 then 64 retain subsets until their length covers
the requirement or four sites have been chosen. In a remaining
branch the ratio of the occupied smaller weight to the residual
requirement is at least one. Raise this ratio to any power up to
the remaining list length, reduce duplicate indicators, cap each
coefficient at one and round upward. A capped term that contributes
already supplies one. Otherwise the contributing terms on the
thinned set are unchanged or increased. This gives a positive
polynomial of at most four distinct sites per term.

For a prescribed subset J in a term K with largest length r′,
start with the largest length. For a smaller length w≥2, at least
r′/w−1 centers of w intervals lie strictly inside a chosen largest
interval. Those sites cannot be used. Thus the number of extensions
is at most the product of C(N(w,r′)−J_w,K_w−J_w) from First §5,
including the unreduced bound for length one. If a fixed site
conflicts, the extension count is zero. Multiply by the rounded
coefficients and the full dated prices and sum to obtain V_J.
The integer construction of First Lemma 7 gives
V_J ≤ H_t ∏ α_w. Indeed its order-l condition
f^l h ≥ M_l (2^25 · 2^20)^l, multiplied by the product of the
chosen scale factors and divided by 2^80(32B)^4, gives precisely
this inequality before upward rounding. D and O are separate
singleton terms. Complete roots at t≥36 have no outgoing excess.
Use the shared-boundary recurrence of Sites §2 with one far
marker at t=43.

All increments to ordinary prices use roots at least ten dates
earlier, whose vectors were determined through age nine relative
to the slot. Thus there is no circular price choice. For A and
guard destinations only, a prior block with no unresolved slot
in j<t≤35 has no such donor. Dropping those vectors is valid
pointwise. Keep full prices at all sources. After replacing A
numerators by the block ceiling p, the m′ additional arrivals
have position factor bounded by

    B^(−m′) ∏_(l<m′) max(0,p−c₀−l).

This uses the earlier deduction before adding donor increments.
All arrival bit costs except the compulsory one remain separate.

## 5. The forward calculation

Use the [word law](Uniform2754WorkerThreeEarlyFirst.md) of First
Lemma 8. For clarity, at book size n and fixed target word let
L(I) count helper words losing strictly on positions I. For forced
nonresolution on a mask I the numerator of a run starting at l is

    P_l(w) = Σ_(l≤d<4, d∉I) 2^(3−d+l) L(I∩[l,d))
             + w 2^l L(I∩[l,4)).

Divergence at d resolves that turn and requires d−l equal bits
before it. Survival to the end contributes w. There is only one
word for the entire run. All runs within this block are on
different labels. For c₀ entering runs, m′ additional arrivals,
and b compulsory arrivals (zero or one), take the degree-h
coefficient in

    P_0^c₀ (Σ_(l supported) P_(l+1))^m′ F,

where F is one or the compulsory P_(l+1). Sum over target words
with multiplicity. Inclusion-exclusion over masks I containing
R gives the count with exact unresolved mask R, since a draw with
a larger unresolved set cancels. Divide by

    n (16n)^(c₀+m′+b) (2B)^m′ m′!.

The compulsory position and bit are already paid. Each additional
arrival pays a half and the reciprocal factorial cancels the order
of the labels. Round these entries up to the common grid 2^−320
and multiply by the falling numerator of §4. All subsequent
operations are nonnegative. Use m′+b ≤ 14 and exit count
c₀+m′+b−h, including survivors that arrived on the last turn.

The state consists of a center count, three bits f and a Boolean
recording whether the preceding exit limit was exceeded. At block
start f records activity of each of the three preceding blocks.
Activity means some unresolved t with j<t≤35, even when that slot
is free. Update to (2f+activity) mod 8 on the exact mask. The most
recent preceding block has lag at most seven to an ordinary A, so
the arrival vector uses ⌊f/2⌋. At the terminal guard only block
eight among the last three can contribute, giving index ⌊f/4⌋.
Earlier roots are always retained. The guard charge is the smaller
of one and the common-column witness sum of Sites §5 at this count
and flag. Date-45 tests use no tested guard label by Sites §3.

Start at c₀ with mass C(q,c₀)(u−1)^(q−c₀)/u^q. For each exit
bracket retain precisely the histories admitted by its limit
that exceed the preceding one at least once. All histories in
the first bracket start marked. The limits at blocks zero through
eight are 1,2,3,5,8,13,20,33 with two extra exits at block zero
of width 16. Later blocks have only the permanent limits. Every
retained history lies in one bracket since block zero has no
arrivals and later blocks have at most 18+14 runs.

Write V for mass before a modification and Z for mass that already
paid the default coefficient or used a modification. Enumerate
the 128 binary choices of §3, including the independent compulsory
bit, and keep their first-root weights in units 1/(128·2^224).
Initialize V with the starting mass and Z with that mass times
the integer default coefficient. For a block let X denote the
normal transition and Y the weighted sum of modifications at
slots in this block. Require j unresolved in its own block.
In a free transition keep the exact mask but replace the designated
factor by one. In a compulsory transition change the word law
and exit count with b=1. Then

    V′ = V X,         Z′ = Z X + V Y.

Induction gives exactly one default or one modification in Z.
In particular two compulsory arrivals can never enter this sum.
Use only marked states of Z at the end, multiply by the exact
guard continuation and divide by the common first-root scale.
The positive sum is the same bracket difference as First Lemma
10 before the two backward roundings. No subtraction of schedules
priced at different limits is involved.

The [interval checker](scripts/deep_first_interval.py) starts
with integer mass scaled by 2^256 u^q. Both matrix numerators use
a common divisor 2^320 (2^88)^4 per block. Round the lower vector
down and the upper up **after** summing each output component.
Induction in the displayed recurrence puts the exact enhanced
price between these vectors. All final divisions and guard products
use rational arithmetic. Add the spill S once and multiply by the
physical tick weight. An upper endpoint below an integer allowance
therefore proves the required numerical comparison, conditional
on the physical charges just described. The lower endpoint bounds
the enhanced price from below, with no lower claim on the event
probability.

## 6. Check and scope

Run from the repository root.

```sh
python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeEarlyCheck.py
python3 -I -B docs/reduction/scripts/deep_first_interval.py early
```

The first check includes 29,073 interval records, 1,022 near words,
172,430 images, 156,588 reinsertions, 297,465 price comparisons
and 752,688 law coefficients. The second uses EarlyCheck's word
operators with a separate forward interval. It shares the date
prices, interval inputs and guard column counts. It covers
17·8·((21+26)+(22+26)+(23+26)) = 19,584 cases.

| Width | Number of loads | Sum of integer allowances |
|---|---:|---:|
| 16 | 17 | 211,675,572 |
| 32 | 17 | 177,127,020 |
| 64 | 17 | 1,690,047 |

For each pair, let [l,h] be the computed tick interval and
t = ⌈h⌉. Both l−(t−1) and t−h are at least 0.008107 tick,
and h−l is at most 10^−12 tick. All 51 integer allowances
agree individually with the backward replay at this checkpoint.
Their sum is 390,492,639. This establishes the numerical part
of he. The ticket and schedule inequalities and the correspondence
of the tables with the Lean events remain paper arguments.
