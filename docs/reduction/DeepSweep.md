# A forward check of the Sweep premise

This is a paper proof of the large-load row hs at 2,752 bytes.
References are to main at `474c36eb14c3`. The new check evaluates
a positive sum for each exit bracket. It uses exact integer
transitions with no directed rounding inside that sum. It shares
the site prices, rank profiles and terminal column table with
[Sweep](Uniform2754WorkerThreeEarlySweep.md). The physical argument
below specifies where those inputs are used.

## 1. Claim and choice of rational witness

Use the notation of [LargeSweep](../../src/Uniform2752LargeSweep.lean).
Define Rp k q to be R⁺(16·2^k,q) of Sweep §5 for 46 ≤ q < edgeCut k,
zero elsewhere. The four statements needed by sweep_row are

```lean
hR : ∀ (k : Fin 3) (i : ℕ), live k i → 46 ≤ i + 1 →
  prob (i+1) (fun a r => Event.regular k a r) ≤ Rp k (i+1)
h16 : sweepSum Rp 0 ≤ 1199707
h32 : sweepSum Rp 1 ≤ 4037459
h64 : sweepSum Rp 2 ≤ 47150
```

The first is a physical bound, the others are rational sums. By
union_le_regular and sweep_row they imply the 5,284,316 tick premise
of [large_note](../../src/Uniform2752LargeCut.lean). The disjoint union
of first slots is included once, so there is no factor 44. All prices
below are before multiplying by 2^20 · 10^6 · weightW k q.

Fix a live pair, q = i+1 and u = 16·2^k. Set B = 2048. Use
[draw, drawSite and sameEnd](../../src/Alias29ContactsDraw.lean) on
the target and each of the q independent labels. Each coordinate
then has an owner, 44 fair turns, eleven independent rank words and
one terminal column. Preserve the dependence of the four digits
within a word. Positions evolve by x ↦ 2x+b modulo 2049.

## 2. Covering a draw and paying for exceptional counts

Call the target positions w_t and its turns b_t. A center run
begins initially at the target or by arrival from
A_t = w_t+1024+b_t with the opposite turn. It continues on equal
turns, then exits at displacement ±1, or reaches 44. A label cannot
enter twice in four turns. Its displacement after an exit stays
nonzero and has magnitude at most 2^(d+1)−1 after d further turns
within the block. Thus each run in a block uses a separate word.

Before conditioning on a center set, discard draws exceeding 29
initial centers, 15 at date four, 12 at any of the ten remaining
four-turn boundaries, or 14 arrivals in any block. Conditional on
the target, labels are independent. The probabilities for one
label are 1/u initially, 1/(16u) at four and at most 1/B at later
boundaries. Indeed u·2^s consecutive integers have at most
⌈u·2^s/2049⌉ representatives at any residue, and u·2^s is a
multiple of B from the first supported contact. Earlier A sites
are outside the initial interval. Each supported A also requires
one prescribed turn. Summing over four dates gives 1/1024 for a
block. A union bound over subsets costs

    S = C(q,30)/u^30 + C(q,16)/(16u)^16
        + 10 C(q,13)/B^13 + 11 C(q,15)/1024^15.

No restriction by regularity is used to obtain S.

On a remaining draw a slot t is resolved if a center diverges or
follows with digit at least the target digit. Otherwise, as in
[Sites §2](Uniform2754WorkerThreeEarlySites.md), ask for occupancy
of D_t = w_t+1024+(1−b_t), or O at the next date, or markers below
the outer child. Here O is w_(t+1)+1024 plus 2 if b_t=0 and minus
1 otherwise. Without D or a resolving center, the sibling is neither
visited nor supplied by a good send. Valid forces it to be joined.
Without O, both parents of the outer child are unvisited. Hence
the child y=4w_t+3(1−b_t) at t+2 is unvisited and joined.

For t ≤ 35, depth eight below y lies at s=t+10 ≤ 45. Unblocked
indices give distinct known sites because the width 256 is smaller
than the modulus. In a window of width at most 1024 the two children
per site are distinct across the window. At most q can be sent.
Iterate the inequality twice the joined count ≤ q plus the next
window count for r=min(3,46−s) steps. Thus at most

    min(256, ⌊(K_(s+r)+q(2^r−1))/2^r⌋)

indices can be unblocked, using the known-site bound K from
Sites §2. The checker confirms that this endpoint expression
gives exactly the window count used by the price. Remove both
age-seven endpoints at t=35 to avoid the guard, losing at most
two covered indices. Write c_t for 256 minus the window count
and that loss. The checked c_t are positive. The K input uses
the generated Cyclic.good witnesses, whose kernel replay remains
a separate obligation.

A marker X(i,x) at position 2^i y+1024+x, 0 ≤ x ≤ 2^i, covers
length w = 2^(7−i) at an endpoint and twice that inside. The sum
of occupied lengths dominates the size of their union. There
are three markers of length 128. Let Z sum the occupied smaller
lengths. On a regular unresolved slot the nonnegative polynomial

    Q = D + O + Σ_(w=128) X + Z^d/c_t^d

is at least one. Use d=4 through q=51, d=3 through q=60 and d=2
above. Reduce positive powers of a site to that site. The constant
one is another valid choice. For t ≥ 36 use the full tree charge
of Sites §2. Either a half is supplied by its boundary marker or
both of its children must be covered. The product of the two
half charges therefore dominates full coverage, starting with
zero at remaining depth zero. At t=43 both boundaries are needed,
so retain just the far one.

## 3. A sum over histories with no conditioning on omissions

Record all actual runs. Sum over ordered lists of m arrivals in
each block with factor 1/m!, allowing their dates in any order.
The labels in the list are distinct, so exactly m! descriptions
of the actual arrivals occur. Choose one monomial per unresolved
slot with its coefficient and a witness label at each distinct
site. For a guard with missing bits choose at most four distinct
noncenter helpers, ordered with the same factorial correction.
If the price drops this guard at the given terminal count, use no
tests there. Each choice to drop a test is deterministic at the
specified count and bracket. At this point each regular retained
draw has total weight at least one. Forget restrictions saying
there were no other visits or arrivals. This increases the sum,
as all terms are nonnegative.

A run schedule with c entering, m arriving and h surviving has
c+m−h exits. Let e be the first of 1,2,3,5,8,13,20,29 bounding
exits in blocks one through eight and bounding exits in block
zero with an additional two at u=16. The last value suffices
since no arrivals occur in block zero, and later blocks have
at most 15+14 runs. The last two blocks have only permanent caps.

For separation, in the last nine turns let v be the target suffix
integer. Relative to the target, A,D,O have residues 1024,1025
and either 1023 or 1026. An X list with lag n=2,…,9 occupies

    1024 + 3(1−b)·2^(n−2) − (v mod 2^n) + [0,2^(n−2)],

where b is the leading bit of the n-bit suffix. The checker
enumerates these intervals and checks disjointness. At 44 the
possible terminal offsets including zero solve |4x| mod 2049 ≤ 3
in signed representatives. Only 0, ±512, ±513 and ±1024 occur.
The retained X lists at 44 avoid them. At 45 the X lists with
the far-end rule avoid both children of these offsets, of an exit
and of O at 44. Thus no bit used to reach 45 is taken from a
column being tested. Same-date arrival and guard lists already
require distinct labels. Keep these restrictions before enlarging
any sum of position prices.

## 4. Removing the dependence between slots

Fix the target route, initial center set, run schedule, resolution
outcomes and any selected guard offsets. The bounds below are uniform
in the tested rank words and terminal columns. Regard the bit factors
of the runs as already extracted. Work on the remaining product of
contact indicators. At this stage there is no assumption that a
label used at an earlier slot is fresh.

For each successive contact keep its label's last record. A label
with no record except its exclusion from the initial center set has
at most

    (⌈u·2^s/2049⌉ − ⌊2^s/2049⌋) / ((u−1)·2^s)

mass at a prescribed site at s. Removing one owner deletes a
consecutive interval of length 2^s. A released label after lag l ≥ 11
has mass at most 1/B by counting residues. For 1 ≤ l ≤ 10 split its
probability into a part at most 1/B and an excess δ/B, where δ is
2^(11−l)−1 at reachable destinations and zero elsewhere. Use the
larger of q and qB times the fresh bound as L_s on supported dates.
Drop unsupported positions first. Those have u·2^s ≤ 1024 and no
prescribed site is reachable from the initial interval.

For a run exit, the possible additional ordinary charge occurs only
at lag ten. Its numerator is at most e, plus two at u=16 when the
source is in block zero. For guard heads the possible exit lags are
nine and ten, both in block eight, hence the bound 3e. These follow
from the exit displacement ±1 and [Sites §4](Uniform2754WorkerThreeEarlySites.md).
For a D, O or X release keep the excess as an edge from this release
to the head. Each contact has at most one such predecessor and at
most one successor, since a record is replaced on use. At fixed
edges, induct backward on the list of contacts uniformly over each
feasible assignment prefix. A head has its label fixed by its tail
and pays only δ/B. At a nonhead sum the at most q remaining base
contributions and the exit excesses. This also pays for a nonhead
which is itself a tail. A later visit must use unexposed bits after
the last record. A failed compatibility condition contributes zero.
This proves the sum over directed matchings with the stated weights.

For each root t ≤ 35, let r be the maximum of the ordinary incoming
numerators P at t through t+9. On reduced monomials define Φ by
giving a product of l distinct variables weight (r/B)^l. For every
specified set J of distinct tails of that root the price of the
terms containing J obeys

    Φ(Q[J]) ≤ H_t · ∏_(x∈J) A_t(w(x))/2^23,                            (1)

with the division inside the product. Here use Sweep §4 before
rounding H up. To verify (1), expand Z^d after imposing X²=X.
Let V_J be B^d times the Φ weight of the terms containing J,
M = V_empty, Y = r B^(d−1) c_t^d and N = M + 5Y. Include the
omitted small endpoints for this estimate. The empty price is
N/(B c_t)^d. If this is at least one choose the constant root,
which has no tails. Otherwise each singleton alternative D, O or
large marker needs only ⌈2^23 Y/N⌉, and cannot coexist in a term
with any other tail. For small weights use h with

    h^l N ∏_(x∈J) V_{x} ≥ (2^23 M)^l V_J,     l = |J| ≤ d.

Then A_t(w) = ⌈h V_{w}/M⌉ suffices by multiplication. The
[rate calculation](scripts/Uniform2754WorkerThreeEarlyRates.py)
checks the inequalities over the admissible weight multisets by
the triangular moment updates and mixed differences in Sweep §4.
A larger tail set has no term. This calculation uses a formal
linear functional only.

To justify the order of elimination, the ordinary destination
band is [1024,1536] relative to the beginning of the last nine
turns. A donor in the same nine turns reaches residues in
[−256,767], disjoint from that band modulo 2049. Thus an edge from
root t to a site of root v requires t+10 ≤ v+9. For guard heads
the earliest possible root lag is nine, by the offset test in
Sites §4. No root from 36 onward sends an edge.

At a head y write Δ_t(y) for the sum of δ(x,y) A_t(w(x))/2^23
over sites of root t. The base with exit allowances plus the sum of
all Δ_t(y) is bounded by the integer P(y) used in Sweep. For X,
at lag n=s−t a marker of age i has l=n−i−2 remaining turns. Its
image starts at 3(1−b_t)2^(n−2)+(2x−1)2^(l−1) and has length
2^l, relative to the advanced target origin. The arrays of Sweep
§4 take a maximum over the destination and the common target
suffix. The two choices at guard lag nine have starting points
differing by 384. Extending the suffix by an older bit retains
the same younger bits. Merging equal sequences of linear forms
preserves the maximum. D and O together add at most 4 and 1 times
the corresponding singleton weights at ordinary lags 10 and 11,
or 10, 4 and 1 at guard lags 9, 10 and 11. In each case divide by
2^23. The support and lag bounds make these prices computable
before the receiving root is priced.

Eliminate roots in increasing order. After a prefix of eliminations
the remaining sum has their H factors outside and Δ_t added to
every remaining nonhead numerator for every removed t. Indeed the
next root has no incoming edge in the remaining matching. Its
sites each cost at most r/B. Fix all other monomials and edges
and the outgoing edges of this root. Bound its sum using (1) on
the distinct tails. Only now relax distinctness of these tails.
Each destination that is a nonhead of the residual matching may
either stay a nonhead or receive one such edge. This adds Δ_t to
its numerator and proves the induction. The proof allows a head
to be a later tail and never assigns an independent physical
probability to repeated uses.

Finally charge complete roots at t ≥ 36 with p = max P_s/B for
t+2 ≤ s ≤ 45. For height h start with V₀=0 and use
V_(h+1)=p²+2pV_h+V_h²/p. Two subtrees have at most one marker
on their common boundary in a term, since taking a boundary
marker terminates that side. The factor 1/p allows this overlap.
A current marker cannot coincide with a deeper one at the same
date. Take h=44−t, replacing V by p at t=43, and add the D and O
prices. Round the slot prices up to units 2^−112. At this point
all remaining contacts cost their date prices. The bound still
holds for any choice of available resolved slots because including
unused donors in the incoming maximum only enlarged the charge.

## 5. Summing over the remaining words and runs

At 44, after translation of the target to zero, at most four
noncenter witnesses are needed for the four guard bits in Sites §5.
For h surviving centers and b extra witnesses let D(h,b) count
ordered columns and offsets giving all four bits. Conditional on
the target column the helper columns are independent. The
separation proved in §3 permits the same calculation when other
helpers have a prescribed turn at 44. Averaging that common target
column last gives the continuation

    min(1, Σ_(b=0)^4 D(h,b) (P_G/B)^b / (1020^(1+h+b) b!)).

The alternative 1 drops the test for this h. No denominator for
choosing the six offsets is needed, since they are already summed
in D and the position price bounds each specified offset.

For a block, fix a target word and a subset I of positions where
no center may resolve. Let L(J) count helper words losing strictly
at all positions of J. A run starting at position l has numerator

    U_l(w) = Σ_(l≤d<4, d∉I) 2^(3+l−d) L(I∩[l,d))
             + w 2^l L(I∩[l,4))

over denominator D = 16 times the book size n. Exit at d uses
d−l matching turns and one differing turn, and cannot occur in I.
Survival uses all remaining turns. The rank comparisons use one
word for the whole run. Arrival at turn i starts a run at i+1
and separately pays the incoming position and one turn bit.
Replace the supported position numerators within a block by
their maximum P before taking any mask differences.

For c entering and m arriving runs take the coefficient of w^h in

    U_0(w)^c · (Σ_(i supported) U_(i+1)(w))^m.

Sum over target words with multiplicities and divide by
n D^(c+m). The independent helper words justify the product,
including a run spanning two independent blocks. Multiply by
(P/(2B))^m/m!. For each exact unresolved mask J recover its
numerator by summing the intersection numerators at I ⊇ J
with signs (−1)^(|I|−|J|). This is inclusion-exclusion on
exact counts, with no upper estimates inserted into signed terms.
An exact mask has nonnegative mass and costs the product of its
slot prices. The resulting matrix is nonnegative. This is the
same matrix as expanding the products of 1+(H_t−1)·1[unresolved]
in Sweep §5, by summing first over J.

Open with C(q,c)(u−1)^(q−c)/u^q at 0 ≤ c ≤ 29. For each e use the
same prices for both nested exit tests. Carry two vectors, one
for histories still meeting the preceding limit and one for
histories that already exceeded it. Transfer a term with c+m−h
exits only if within the current limit. If it exceeds the previous
limit, move its mass to the second vector. Once there it stays
there. For the first bracket start in the second vector. Thus
induction over eleven blocks gives exactly the histories assigned
to e. The final dot product of the second vector with the guard
continuation equals W_e(e) − W_e(previous), interpreting the inner
term as zero for the first bracket. Add S once. The preceding
positive cover proves the desired bound for this exact sum.

For each contraction separately, rounding down or up throughout
the backward recurrence brackets its exact value by monotonicity
of every matrix. Subtract the inner upper endpoint from the outer
lower endpoint for a lower bound, and vice versa for the upper
bound. Adding the latter endpoints to S gives R⁺, proving hR.

## 6. Exact check

From the repository root run

```sh
python3 -I -B docs/reduction/scripts/deep_sweep_forward.py
```

The [checker](scripts/deep_sweep_forward.py) uses base 2^600 for
the survivor polynomial. The sum of its numerators over all
degrees is at most n D^before (4D)^order, checked below the radix.
Discarding degrees beyond the survivor cap is exact since degrees
cannot decrease during multiplication. After inversion, the digit
sums for each retained degree are checked against the unrestricted
coefficient. A borrow would increase that digit sum by a multiple
of the radix at the first offending digit. The subsequent products
use ordinary integers with a common denominator per block, and
fractions for the final dot product and bracket comparisons.

All 624 bracket differences lay between the directed endpoints.
For every pair, writing W for the physical tick multiplier, R for
the exact positive sum including S, and t = ⌈W R⁺⌉, the check gave

    t−1 < W R ≤ W R⁺ < t.

The minimum of W R − (t−1) and t − W R⁺ across all pairs is at
least 0.020396 tick. The maximum W(R⁺−R) is at most 10^−12 tick.
The sums of t are

| Width | Loads | Sum |
|---|---|---:|
| 16 | 46…68 | 1,199,707 |
| 32 | 46…72 | 4,037,459 |
| 64 | 46…73 | 47,150 |

These give h16, h32 and h64 on the original weights. The independent
calculation starts at the word profiles and the supplied prices.
It checks separation and the endpoint form of the coverage bound
separately. It does not enumerate the ticket event, certify the wave
witnesses in Lean or independently derive the donor maxima.
