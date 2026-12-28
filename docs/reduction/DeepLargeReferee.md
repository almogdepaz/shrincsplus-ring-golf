# Referee check of the direct high-load price

This review concerns [Large](Uniform2754WorkerThreeLarge.md) at the 2,752-byte
target on main at `5ec05bd86593`. The cut and addition are in Lean. The
four physical price bounds still need proofs. The arithmetic below checks
upper tariffs, without evaluating the underlying events by enumeration.

## Interface on main

[LargeCut](../../src/Uniform2752LargeCut.lean) proves the following
conditional theorem in `Short2755.Primary.RootGame.Alias29.Reentry`.

```lean
theorem large_note (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
    (hs : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
      2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316)
    (he : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
        ≤ 390492639)
    (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
      else 0) ≤ 9286386)
    (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
      else 0) ≤ 114961936) :
    10^6 * largeBill (during deepRate) ≤ 520025277 / 2^20
```

Here `live k i` means `28 < i+1 ∧ i+1 < edgeCut k`. Write q = i+1,
u = 16·2^k, E j = deepAt j k q, and W = 2^20 · 10^6 · weightW k q.
The weight includes one unit cap. The following steps are proved on
main in LargeCut.

* `deepRate_eq` gives `deepRate k q = Load.unitCap k * unionProb k q`.
  Disjointness comes from `deepSum_ind`, using first-slot uniqueness.
* `large_cut` sums `weightW k q * unionProb k q` on the live pairs.
  The support has 40, 44 and 45 loads. The three upper limits are
  inclusive at 68, 72 and 73 by [edgeCut](../../src/Alias29ContactsWaveCases.lean).
* `union_split` permits one event A per pair. `large_rows` multiplies
  the four bounds by nonnegative weights and combines them. The weights
  are already inside each displayed premise.

## Sweep for hs

[LargeSweep](../../src/Uniform2752LargeSweep.lean) proves

```lean
theorem sweep_row (Rp : Fin 3 → ℕ → ℚ)
    (hR : ∀ (k : Fin 3) (i : ℕ), live k i → 46 ≤ i + 1 →
      prob (i+1) (fun a r => Event.regular k a r) ≤ Rp k (i+1))
    (h16 : sweepSum Rp 0 ≤ 1199707) (h32 : sweepSum Rp 1 ≤ 4037459)
    (h64 : sweepSum Rp 2 ≤ 47150) :
    ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
      2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316
```

Use `Rp k q` equal to the rational returned by `EarlySweep.bound u q`
on this support and zero off it. The three width inequalities are
numerical. `hR` is the paper bound in [Sweep](Uniform2754WorkerThreeEarlySweep.md)
using the simultaneous position charges in [Sites](Uniform2754WorkerThreeEarlySites.md).
The inclusion `union_le_regular` is proved on main. This is why
Sweep can cover all 44 dates for 78 pairs despite appearing originally
in an early-date calculation. No multiplier of 44 is needed.

## Early and middle rows

Use the same A for both premises. On the 51 pairs with 29 ≤ q ≤ 45
take A to require at most 33 initial centers, 18 centers at date 4,
12 at each of 8,12,…,44 and 14 arrivals in each four-turn block,
including any compulsory arrival. Use True elsewhere. These restrictions
are on the actual draw before choosing a bracket. The separate Sweep
limits of 29 and 15 at dates 0 and 4 apply only to hs.

Here are the sufficient statements for each such pair. In these
formulas `S` is `EarlyBlocks.spill u q`, `L` is `Early.low u q`,
and `M` is the sum of the ten fractions in `Large.middle_row u q`.
These abbreviations denote rational values to be supplied in Lean.

```lean
prob q (fun a r => ¬ A k q a r) ≤ S
(∑ j ∈ range 26, prob q (fun a r => E j a r ∧ A k q a r)) ≤ L - S
(∑ j ∈ Ico 26 36, prob q (fun a r => E j a r ∧ A k q a r)) ≤ M
```

All three are paper steps. For the first, use the four subset union
bounds of [First §8](Uniform2754WorkerThreeEarlyFirst.md) with independent
labels at fixed target. For the second, use the proof of Lemma 11 up
to the addition of the spill. The conclusion of Lemma 11 alone would
be insufficient, since an exceptional draw outside the early union
also needs paying. The count caps imply at most 33 exits in block zero
and 18+14 or fewer in the next eight. Thus the last bracket includes
all retained histories. Both directions of a bracket difference must
use the same prices with the inner term rounded down.

For the third, the terminal extension in Large §2 changes a set count.
With s = j+10 and r = min(h,46−s), each open cell has descendants
either known at s+r or below a send at one of the r steps. At most
q sends per step contribute q(2^r−1) images in total. Extending
formally by h−r doublings multiplies this count and the known-site
cap by at most 2^(h−r). There is no use of turns beyond 46. The
resulting 850 integer inequalities against the original caps have
minimum slack 14. The first nine levels exist even at j=35.

For a guard at 44 put n=44−j. The near non-arrival releases at
j+z+2. Its lag-nine excess is three when n=z+11. The lag-ten unit
is already present. For n=10, the two required prices are 10 and
22+26·31/15. Subtracting 7 and 13 and rounding up adds 3 and 63.
For n=9 the age-eight interior positions have displacement 514…1023
from the target. They cannot share a guard test. For earlier ages
a positive column gives displacement −510…127. Only the nested
far endpoints remain, giving 15 and 403/15 before rounding. The
resulting additions are 15 and 27. These changes affect guard heads
only. The ordinary first price still includes date 44 at j=35.
The simultaneous assignment, compulsory bit and separation from
date-45 column tests still use First §§3–7 and Sites §3.

The numerical premises for he and hm are respectively
`∑ W·L ≤ 390492639` and `∑ W·M ≤ 9286386` on the 51 pairs. The
common spill appears once in L. No restriction by A is required in hf.

## Final row hf

Fix k, 29 ≤ q ≤ 45, and p : Fin 44 with j = p.val ≥ 36. Put
U = Load.unitCap k and C = 2^20 * 10^6 * npos k * Load.common k q,
so W = C·U. The Lean steps below have no hypothesis q ≤ 28.

* [Physical.partition](../../src/Uniform2754ChainRepairPhysicalClasses.lean)
  gives `occurrenceCost (deepAt j) k q = ∑ m, piece k q j m` here.
  Also `occurrenceCost (deepAt j) k q = U * prob q (deepAt j k q)`
  by unfolding and `avg_mul`.
* For j < 40 and m : Fin 9 with m.val < 8, `ordered p m` follows
  from its [definition](../../src/Uniform2754ChainLateProofDefs.lean).
  [outerDraw](../../src/Uniform2754ChainOrderedProofFourth.lean) gives
  `piece k q j m ≤ U * avg (fun x => avg (runBill (n:=q) k p m x))`.
  [regionBound](../../src/Uniform2754ChainOrderedProofCarrier40.lean)
  bounds the inner average by `atRegion k p m hq x` for hq : 0 < q.
* For j ≥ 40, [closeOuter and guardAt](../../src/Uniform2754ChainOrderedProofLastFour.lean)
  give `occurrenceCost (deepAt j) k q ≤ U * avg (fun x => avg (shortBill
  (n:=q) k p x))` and `avg (shortBill (n:=q) k p x) ≤ regionTotal k p hq x`.
  This is a sum bound. No correspondence between individual physical
  pieces and the rounded columns at stop 44 follows.

Write G d for the unrounded right side of [Guard (7)](Uniform2754WorkerThreeGuard.md)
at degree d, with W as above. Let x be the inflated moments in Large
§4, H = 45−j, and B the following rational in ticks for j < 40.

    B = W · min(1,2q/2^H) · ∑ d ∈ Icc 11 q, 2 · count H d (−1) 0 · x d

The remaining sufficient statements at each row are

```lean
j < 40 → ∀ m : Fin 9, m.val < 8 → C * piece k q j m ≤ G (m.val+3)
j < 40 → C * piece k q j 8 ≤ B
40 ≤ j → W * prob q (deepAt j k q) ≤ ∑ d ∈ Icc 3 q, G d
```

These are paper steps. The first and third use the cohort reindexing
and basket identities of [Cohort40](../../src/Uniform2754ChainOrderedProofCohort40.lean)
and [Cohort44](../../src/Uniform2754ChainOrderedProofCohort44.lean).
The selected subset contains no center. Inserting a missing noncenter
factor in Guard (4) only increases coefficients because its constant
in the upper table is at least one. A center need never be inserted.
This matters at j=39, when the center constant is zero. The second
statement uses [Deep §5 (5)](Uniform2754WorkerThreeDeep.md) with
only label 11, via the population mixture, template count and leaf
factor. No projected price for sizes 3 through 10 enters B.

### Joint census and discarded mass

This is the main unproved bridge. Use M, N, Y and E₀ of Guard §2
at one and the same cutoff. The sufficient statements in its notation
are

```lean
∀ c ∈ range (q+1), ∀ π ∈ grid q, M c π ≤ N c π / (2^256 : ℚ)
∀ c ∈ range (q+1), ∀ π ∈ grid q, 0 ≤ Y c π ∧ Y c π ≤ N c π
(∑ c ∈ range (q+1), ∑ π ∈ grid q, (N c π - Y c π)) ≤ 2 * E₀
∀ π ∈ grid q, (∑ c ∈ range (q+1), N c π) = numerators k q j π
```

The first is a paper argument, the next two need the emitted integer
fold and pruning proof, and the last is the terminal summation
identity. The existing [census_le_prefix_general](../../src/Uniform2754LatePrefixBound.lean)
sums out c. One cannot infer the first line from that theorem. For
example, two unit masses at different center counts have identical
marginals but fail pointwise comparison. The proposed refinement
is consistent with [Core.center](../../src/Uniform2754LatePrefixCore.lean)
and [decoded_C](../../src/Uniform2754LatePrefixLanes.lean), which give
the required terminal equality. The restricted offer must restrict
its fee, then propagate the restricted terminal indicator. The
existing [Covers](../../src/Uniform2754LatePrefixCover.lean) quantifies
over all populations with the given profile, so the center filter must
also enter that coverage hypothesis.

Summing the last three lines over the center index gives the exact
hypothesis `∑ π ∈ grid q, max (numerators k q j π - Ysum π) 0 ≤ 2*E₀`
of [prefix_fold_row](../../src/Uniform2752PrefixFoldMoments.lean),
where Ysum π = ∑ c, Y c π. That theorem proves the inflated moment
bound on main. At j < 40 each of B and the smaller labels pays its
own upper estimate for missed mass. At j ≥ 40 only G is used.

The numerical premise for hf sums the eight ceilings of G and one of
B at j < 40, then nine ceilings grouped by min(d,11) at j ≥ 40.
It requires this sum over all 408 rows to be at most 114961936.
This covers 204 additional label-11 prices, 1,632 smaller labels and
1,836 stop-44 output columns.

### A terminal indicator that preserves the marginal exactly

For the Lean port one can define N using the index min(q,s.center).
This avoids a reachability premise when summing terminal indicators.
For fixed profile π and c ∈ range (q+1), take the function

    f_c s = if min q s.center = c then
              terminal row π.recent π.high π.mid s
            else 0

Define N c π as the [FoldLaw.value](../../src/Uniform2754LatePrefixFoldLaw.lean)
of f_c on the final unpruned layer. For **every** state exactly one
c in the range equals min(q,s.center). Sum first over c in each
list entry. The result is the old terminal value, so value_terminal
at accumulator zero proves the last identity above. On a positive
witness s.center is the cardinality of a subset of Fin q. On an
emitted entry the evaluator checks center ≤ recent ≤ q. Thus this
definition gives the same index in both places.

For the first inequality let D be the decoded pattern and multiply
the [offer fee](../../src/Uniform2754LatePrefixTraceCensus.lean) by
the indicator of D.C.card = c. The pattern and tests stay fixed.
On the restricted region filter the witness in offer_covers has
D = patOf v by decode_eq, so the new factor equals one. Injectivity
in the trace bound is inherited by restriction. Averaging the fee
over ranks commutes with this factor since D depends only on routes.
On a positive restricted tariff, tariff_pos for the original tariff
gives legality and the usual price, and the factor gives the extra
equality. Apply [valid_done](../../src/Uniform2754LatePrefixFirstFrame.lean)
with the same local facts and f_c in place of terminal. For a
positive tariff Core.center and decoded_C make f_c equal to terminal,
so terminal_price applies. For zero tariff use nonnegativity.

For clarity, the [Frame.Proof](../../src/Uniform2754LatePrefixInduction.lean)
structure fixes terminal in its done field. Retain nn, start and
next with the restricted tariff and use the preceding modified done
field in a separate induction. Set f_(j+1) = f_c and take f_t to
be step at t applied to f_(t+1). Backward induction bounds the
charge at each valid frame by its allowance at f_t. Indeed the
positive completions are covered by next and the other completions
contribute zero. The last conjunct of next applies since step
preserves nonnegativity. Average initial frames as in RouteLaw.integral.
The edge inequality of the integer fold then transports value at
each layer to the next via value_edges and value_collect. At the
last layer this is N c π by definition. Division by 2^256 yields
the stated joint bound. This argument uses no marginal-to-joint
inference.

For the loss factor, when j is divisible by four the high count is
fixed and at most two mid counts are allowed. Otherwise the mid count
is zero and the high interval contains at most two integers. Every
successor has one center index. The same twofold allowance therefore
covers the joint grid. The checker compares the outputs of the two
terminal rules as integer formulas for all 409,632 combinations of
q, recent count, center count, four flags and block-start status.
206,142 admit one output and 203,490 admit two. This check covers
the final indexing separately from correctness of the incoming
state masses and the pruning recurrence.

## Scope of the review

The cut accounts for 3,432 width/load/date combinations in hs,
1,326 in he, 510 in hm and 408 in hf. No missing case or dependence
on the old selector, endpoint lift, DeltaPriced or OneTerminal was
found. In particular, the local predicate ordered on dates 36…39
is a size test. It does not select a price table. The key proof
risks are the joint census above and preservation of the simultaneous
witness charges in First when the first markers approach the guard.
The checks below do not prove those event inequalities.

## Reproduction and numerical bounds

Run from the repository root with Python 3.11 or later. The end
calculation uses the C++17 and Boost setup in [Prefix fold](Uniform2754WorkerThreePrefixFold.md).

```sh
python3 -I -B docs/reduction/scripts/deep_large_referee.py check
python3 -I -B docs/reduction/scripts/deep_large_referee.py early middle end
python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeLarge.py --part forward
```

The [checker](scripts/deep_large_referee.py) reconstructs the original
weights from the pool integers, checks the two spellings of the
exceptional tails and compares the guard additions with their rational
requirements. It runs the existing price drivers with an assertion
at each final rounding. For rational tariff v and tick charge t the
test is t−1 < v ≤ t, with v ≥ 0. The published digests in Large §5
pin the early rationals, middle ceilings, final joint transcripts and
final ceilings. The forward calculation independently gives 2,380,069
ticks for the middle dates at (16,29), agreeing with the backward
calculation. These checks reuse the drivers for the underlying prices.

| Premise | Width 16 | Width 32 | Width 64 | Ticks |
|---|---:|---:|---:|---:|
| hs | 1,199,707 | 4,037,459 | 47,150 | 5,284,316 |
| he | 211,675,572 | 177,127,020 | 1,690,047 | 390,492,639 |
| hm | 5,551,413 | 3,702,880 | 32,093 | 9,286,386 |

For hf the 408 groups give 114,961,731 ticks from Guard and 205
from B. All 816 equalities at the upper rounding endpoint are zero.
The maximum template degree at stop 44 is 1+2^(44−j). Hence dates
41, 42 and 43 leave 2, 6 and 8 columns empty per pair, respectively.
The checker verifies their locations.

The table gives lower endpoints for the sums of unrounded tariffs.
Each upper endpoint is the displayed lower endpoint plus 0.000001
tick, excluded. The floors are calculated using exact fractions.

| Part | Conversions | Lower endpoint in ticks | Charged ticks |
|---|---:|---:|---:|
| hs + he | 129 | 395,776,887.976888 | 395,776,955 |
| hm | 51 | 9,286,358.958401 | 9,286,386 |
| hf | 3,672 | 114,959,777.730496 | 114,961,936 |

Thus the four allowances give 520,025,277 ticks. In µG,

    495.934750 < 520025277 / 1048576 < 495.934751 < 495.935.

The difference from the booking of 1,012.982 µG is exactly
67,770,417,079 / 131,072,000 µG. This is conditional room for this
one price, subject to the physical proofs above.
