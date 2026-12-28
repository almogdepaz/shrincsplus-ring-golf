# Exact rear passes in four pieces

For the [single-slot bank](WarmMenuShare2752.md), use the
[merged allowances](WarmProduction2752.md) and the original
[53D+4 bit width](WarmMenuBound2752.md). At D=28 this replaces
one 29×29 plane by four independent 16×16 planes including guards.
Each plane takes 30.44% of the original area. Evaluating all four
costs 21.76% more area in total. These ratios do not account for
bit masks, repeated work or proof overhead.

## Ordering

Keep one packed word per live (fee level, positive residual)
at its maximum requested local allowance d. Compute low fee
levels first, in increasing residual order at each level. Thus
a single-action child is earlier at the same level, and a
repeated-action child belongs to a completed level. Use one
for nonpositive residuals and explicit stops. At positive
residual with no levels left use zero. A missing nonterminal
entry is zero through the requested degree when its minimum
number of pushes to reach the unit exceeds the demand. If the
root set is divided into batches, propagate the demands again
from just the roots of each batch. No consumer needs a value
from another batch.

Put the plane for n pushes at offset d−n, least significant
plane first. A request for allowance e≤d shifts right by d−e
whole planes. A push from allowance d−1 to d preserves the
offset since it increments n. The constant plane is the last
one, so its fresh correction needs only a shift right and
back. At a Horner stage j take allowance d−j, including for
the child before applying its integer weight. All operands
align with this convention. High zero planes require no space
in the natural number representing the result.

## Coordinates

For n pushes use either s or n−s on one axis and either h or
n−h on the other. A push increment b becomes 1−b upon flipping
the axis since the push also increments n. Permute the four
fee coefficients accordingly, including their fresh versions.
Induction identifies the transformed coordinates. This is a
permutation at each n, so the original digit bounds still hold.

Retain each axis through floor(D/2). Future increments are
nonnegative and discarded coordinates cannot reenter. Reserve
one guard row and column for the single push before masking.
Clear both guards after a single-action sum and at **each**
Horner stage. This prevents any spill into the next row or
plane. For each original coordinate at most floor(D/2) take
the unflipped piece. For larger coordinates take the flipped
piece, whose coordinate is then at most floor(D/2) since n≤D.
This assigns every output exactly once, including the overlap.

## Check

Run `python3 -I -B docs/reduction/scripts/warm_trim_2752.py`
for the four pieces of the fresh slot 8 at load 12. The
[script](scripts/warm_trim_2752.py) compares every bit of
each root with the corresponding projection of the ordinary
forward-order exact calculation in WarmNormal2752. The printed
remainders allow small kernel timing probes. They are not a
substitute for checking the full words.

Add `--large` for slot 10 at loads 16, 20 and 24 and slots
8 through 11 at load 28. The largest two passes split their
root sets into four independent batches.

| Load 28 slot | First batch | Second batch | Third batch | Fourth batch |
|---|---|---|---|---|
| 10 | 260, 332 | 352, 356 | 360, 364 | 368, 372 |
| 11 | 64, 208, 340, 400 | 352 | 364, 376 | 388 |

The [normalized alternative](WarmNormal2752.md) is independent.
Its full `--all` comparison across all 111 passes found 1396626
positive root digits. All zeros agreed and the maximum relative
excess before restoring the scale was at most 2^−67.

For all rear passes at degree 21 or lower, keep one batch.
At degrees 22 to 24 split multiple caps after the fourth
in sorted order. At degrees 25 to 28 use consecutive pairs
except for slot 11 at degree 28, which uses the table above.
Single caps need no split. The inventory check gives 141
batches and 19714 states before quadrant replication, up from
111 passes and 17154 states. The 32 full-word comparisons in
the large check all agree with the untrimmed calculation.

## Kernel tests and grouping

The probes WarmSplitQ12.lean, WarmSplitQ16.lean and
WarmSplitQ20.lean on bramcohen/w9-warm-live at 02d49dd8c4
checked remainders of the low-low quadrant under an 8 GB
limit. The serial run had zero private imports. All three
used only propext. Q12 uses fresh slot 8. Q16 and Q20
use all eight fresh slot 10 caps.

| Load | User s | Peak GB |
|---|---:|---:|
| 12 | 0.83 | 0.93 |
| 16 | 2.49 | 2.45 |
| 20 | 2.80 | 4.51 |

The growth leaves too little headroom to run the eight caps
together through load 28. To reduce temporary values, replace
two separate small multipliers a and b in a line of a push by
the single multiplier a + b·2^bits. Distributivity gives the
same line, including after subtracting the fresh correction
on a. When the marked line has exactly four times both
coefficients of the ordinary line, including in the fresh case,
obtain it by an extra two bits of shift. This is the second
kernel in WarmPair2752.lean at d302e6a2ac on the same branch.
It uses a larger multiplier, so time should be checked as
well as peak memory.

A split calculation can produce all four quadrants in
independent proofs. Sending the words to composition and
then to the scalar checks while retaining that independence
requires further work. An expression that names a previously
checked word may still recompute it during reduction.

## Full split projection

The following checks at d302e6a2ac used a serial 8 GB limit,
zero private imports and only propext. All are low-low
quadrants of the fresh high pass at load 28.

| Module | Caps | User s | Peak GB |
|---|---|---:|---:|
| WarmCap28S10 | 368, 372 | 1.57 | 6.02 |
| WarmCap28S11 | 364, 376 | 1.93 | 4.44 |
| WarmCap28S8 | 435 | 2.88 | 5.55 |
| WarmCap28S9 | 386 | 2.49 | 4.92 |

S10 uses the first kernel and the others use the paired
multipliers. The largest measured peak of 6.02 GB is for
a single menu check. This leaves 1.98 GB of nominal headroom.
The check does not include the front, multiple rear passes,
consumer or proof of support. For the [budget calculation](scripts/warm_trim_budget_2752.py)
run `python3 -I -B docs/reduction/scripts/warm_trim_budget_2752.py`.

* The rear has 141 batches and 564 quadrant checks. Charging
  2.88 user seconds to every check gives 0.4512 user hours.
  The largest estimated span occurs in the tested S8 case.
  Span counts the planes from the minimum to maximum live
  degree per retained child at the parent's allowance. It is
  a work proxy, not a storage guarantee.
* The 203 front passes use the [sparse timing](WarmNormal2752.md)
  coefficients applied to 108610766042 fixed-stride bit positions,
  plus 0.46 seconds per pass. This gives 0.067 to 0.221 user hours.
  The front projection still needs a high-load measurement.
* Adding 0.358 hours for synthetic dots and 0.12946 hours for
  amount reads gives 1.006 to 1.160 hours. A sensitivity case
  adding another 50% across all costs gives 1.509 to 1.740
  thread-hours. That would leave 43 to 51 microseconds per
  output slot under three hours for composition, dual generation,
  repetition, proof checks and any further costs. The 50% is
  an assumption. Measure actual user plus system time.
* The script serializes 576775 bytes of Lean definitions for
  policies, fields and schedules. It uses two bits per policy
  decision, five 32-bit fields per level, seven header bytes per
  pass followed by ten bits per cap, and nine count bits plus
  fourteen bits per entry at each level. A plan applies across
  quadrants. This source sizing does not compile the registry.
  Adding the [lane allowance](WarmScale2752.md) of 452380 bytes
  gives 1029155 bytes. A further 900000-byte allowance for all
  other generators and proofs yields 1929155 bytes. The latter
  allowance remains unmeasured.

## Production dependencies

1. Check the fields and policy bounds once. Use the
   [support masks](WarmProduction2752.md) to verify a supplied
   schedule. Require root coverage and closure of every live
   child at its requested allowance. Check strict residual
   order and the degree bound. No minimality proof is needed.
2. Prove low-digit projection, one push, Horner truncation
   and the two coordinate flips before instantiating the
   sparse table induction. Use the [uniform carry bound](WarmMenuBound2752.md).
   Give each cap a theorem for an arbitrary retained index.
3. Compose in the same flipped coordinates using the
   [constant-term rule](WarmMenuShare2752.md). For a product,
   re-space each input so each inner stride exceeds the sum of
   the two maximum retained indices. Project back to the
   retained quadrant immediately. One guard suffices for a
   push but can fail for a product. At total degree at most D
   at most one factor can have degree above floor(D/2).
   Split each factor into low and high parts. The exact product
   through D consists of the all-low term and one term per
   possible high factor. This permits checking a single high
   pass alongside smaller factors.
4. For each candidate add the disjoint parts **before**
   coefficientwise maxima. A sum of separate maxima can be
   larger and would need a new cash check. After forming the
   exact maxima, use the [lane rules](WarmLanes2752.md) and
   [carry proof](WarmRound2752.md). Read the actual dual
   and perform the scalar comparison. The next measurement is
   the largest front pass and a composed rear quadrant with a
   real consumer. The cost of certifying or recomputing values
   across these boundaries remains open.
