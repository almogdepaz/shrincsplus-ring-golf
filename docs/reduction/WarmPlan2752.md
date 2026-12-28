# Lean plan for the warm and terminal bound at 2,752 bytes

Target [four_total_of_delta_at](../../src/Uniform2752ChainWarmFour.lean)
with S = 27239333728/10^9 and T = 103713903664/10^9. Work in µG
until the final division by 10^6. The result before the truncation
fee is 1062.628088447 µG. The fee of 0.123 is added once outside
this theorem. [Warm inputs](WarmInputs2752.md) indexes the direct
and terminal sources. This plan selects the direct evaluation of
finalTicket for the terminal proof. It gives an integer interface
to the replay and size estimates. The kernel checks remain open.

## 1. Direct witness

Use the repaired policy of [Warm charge](WarmCharge2752.md) throughout.
Prove Current by unfolding the no-ticket case at that policy and
checking the shared definitions. Keep the physical selected-policy
argument with the same definitions. A change to the tariff alone
would leave the old policy in the comparison.

For q = t.val + 1 set P(t) to zero at q ≤ 2 and to the individual
load price otherwise. Take delta(t) = P(t) − groupedCaps(t).
At q ≤ 3 check equality with the grouped caps. At q ≥ 4 cancel
groupedCaps(t) and supply the individual Witness at unit 2^500.
Sum 26 scalar prices by integer arithmetic to prove the slack
identity 958914184783 − 931674851055 = 27239333728. This uses
one compatible witness family. There is no need to instantiate
a second table of slack inequalities.

* Port the individual load proofs 3–8, then the common checker
  at 9–11. Validate the generated menu, width, rank and band
  data against the repaired definitions before using a cash row.
* For 12–28 prove the fee and hot coefficient identities in
  [Warm fold §§1–2,4](WarmFold2752.md). Separate the below-cap
  envelope and preserve every raiseTicket division. Choose a
  radix by the actual maximum factor and number of terms at each
  convolution. Prove the coefficient bound before extraction,
  including the seven interleaved channels.
* Prove a generic fold invariant for a fixed q,m,k. The accumulator
  after s steps is the sum over the first s slices of AnySmall.row.
  The inner loops over p and the thermal keys need analogous
  invariants. Use the resulting equality to check a scalar at
  the boundary of a cell. Do not unfold the original row again
  at the consumer. Test a split by s with the same final identity
  if the whole cell retains too much memory.

## 2. Terminal proof with the replay's denominators

Use [measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean)
and [joinedBound](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean).
The first two terms vanish. At 3–19 use
[joined_eq_sum](../../src/Uniform2754LightJoinedSplit.lean) with settingsAt.
At 20–28 use joined_large, LateFlight.flight at the exact two
thresholds, ready_of_prefix, flightUpper and entire in the order
of [joined_large_of_charges](../../src/Uniform2754LightLargeTickets.lean).
Stop at its intermediate bound by the sum of eight subtotals.
The low and high branches now have the same goal.

For fixed q, width index i and stage p take u = Event.width i,
b = 7−p and write w = Load.commonPrice i t · Load.unitCap i · 10^6
as W/D using [billWeight_eq](../../src/Uniform2754LightTicketRecords.lean).
Let A/B be the sum over four positions of
[finalTicket](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean).
For p < 7 use B = 2^192 · deckUnit gridUnit i q b. For p = 7
use B = u^q · deckUnit gridUnit i q 0. In each case the denominator
is common to the four positions. Prove positivity from the factors.
Sum the four terminal integers **after** the individual fee ceilings,
then propagate one continuation by distributivity through the
nonnegative linear updates as in [Walk §1](Uniform2754WorkerThreeWalk.md).
The zero root requires its own proof.

For the printed stage integer C the one required comparison is

    10^9 · W · A ≤ C · D · B.                                  (1)

An upward dyadic bound A ≤ m · 2^e suffices instead. In that case
multiply the left by using m · 2^max(e,0) in place of A and the
right by 2^max(−e,0). For 3–12 use exact arithmetic. For 13–28
prove the unsigned upper implementation against the exact integer
sum. A suitable datatype represents m · 2^e by naturals and a
signed exponent. Alignment by d sends m to ⌈m/2^d⌉, including
the case of a shift past all significant bits. Reduction uses
the same ceiling after multiplication or a carry. A rounded
mantissa of 2^64 renormalizes exactly. Prove these operations
monotone as upper bounds on nonnegative inputs, then induct
over each fold with a bound for every cached continuation.
Keep signed differences, the rank inversion and positive parts
exact, as in [Last walk §2](Uniform2754WorkerThreeLastWalk.md).
The external evaluator and the hashes are regression checks.
They do not constitute proofs of (1).

To assemble the result, distribute the common weight and 10^6
over the width sum in subtotal. In
[total_le_ceiling](../../src/Uniform2754LightRecordCeiling.lean)
take F i p = (W/D)(A/B), units (7−p) i.val = C · 10^6
and ceiling = Σ C for that load. The row inequality reduces to
(1), and the budget is equality by reflection of the eight
indices. The script checks the reflected order j = 3b+i and
the unit conversion at the limiting ratio C D / (10^9 W).
This latter arithmetic check is separate from verifying A/B.

One can also apply total_of_rows in the same file with
s b = (1,1), w = billWeight t and x b i equal to the full
terminal ratio (or its upper bound). The Boolean rowOk then
reduces to (1) after cancelling 10^6. This uses the complete
ticket price and puts no second transition into the check.

**Why stop before the menu records?** The alternative
[TicketRecords](../../src/Uniform2754LightTicketRecords.lean)
interface uses an intermediate menu price and multiplies it
by [stepOf](../../src/Uniform2754LightRecordCases.lean). A ceiling
for the full finalTicket supplies no bound on that different
intermediate price times stepOf. Using the direct subtotal
above avoids the conversion. In particular, applying stepOf
again to the replayed full price has no justification.

## 3. Prefix checks

Use the source settings through 19. At 20–28 construct 27 lanes of
[LateFlight](../../src/Uniform2754LightFlight.lean) with the two
rational ceilings in Last walk §1. Prove each transition once
and pass its output to the next prescription. For each k keep
old debt and the newly rejected part separate through their
respective upward divisions. Check the stronger sum of gross
and old debt before each update for the 192-bit packing argument.
The final prescription at j = 6 enters the first ticket directly.

| q | Widths times loads | Prefix columns at seven prescriptions | Fits at six updates | Ticket inequalities |
|---|---:|---:|---:|---:|
| 3–19 | 51 | 4,284 | 3,672 | 408 |
| 20–28 | 27 | 4,725 | 4,050 | 216 |

The first row counts the full domain if expanded. The earlier
readiness proofs can supply those fits. In the range
20–28 the stream template uses 4,050 individual checks and 6,210
map blocks. A direct proof by indexed list recursion can remove
the per-block source lines while preserving the same mathematical
tests. The [Spill](scripts/Uniform2754WorkerThreeSpill.py) replay
has 4,050 positive spill cases in this range. Combining the two
roundings changes 2,640 results. Across 9–28 there are 7,020
checks, 6,840 positive cases and 4,098 changes.

## 4. Gate estimates

### Size

The script follows local import headers at 1ecf9bd5, once from
the 26 direct load modules and once from the eleven terminal
modules listed in the script. It uses the public build tool's
header parser, counts each reachable tracked module once, and
stops at absent imports. The last two columns count the absent
imports and sum the bytes known for them in that revision's
EXCLUDED.csv. They exclude dependencies beyond those imports.

| Set | Tracked modules | Tracked bytes | Absent | Known absent bytes |
|---|---:|---:|---:|---:|
| Direct only | 771 | 3,491,053 | 40 | 449,887 |
| Shared | 5,372 | 17,722,648 | 409 | 122,380,639 |
| Terminal only | 966 | 3,272,279 | 19 | 594,850 |
| Union | 7,109 | 24,485,980 | 468 | 123,425,376 |

Ninety absent modules in the union have no recorded price.
The old import graph fails both the 1,000-entry and 32 MiB tests
if restored with those tables. Most of the known absent bytes
are shared. Removing one price calculation alone cannot fix
that graph. These figures describe the historical roots, not
the minimum necessary dependencies or a current submission.

For the new high-load streams the 30 CheckSize lane reports at
19–28 reproduce all three [size tables](Uniform2754WorkerThreeLastWalk.md#5-how-much-data-would-the-six-tests-need).
The peak gross plus carry has 188 bits. At 20–28, the explicit
rank grids would use 883,105,217 bytes. The 1,742,850 guard rows
would take 106,334,342 bytes, or 79,247,535 counting only the
382,613 nonzero rows. Instead compute both from the policy.
The 13,500 stream entries occupy 228,426 bytes in decimal lists.
Repeating the load-19 source layout projects to 1,677,542 bytes,
of which 1,449,116 bytes are outside those lists. Aim for one
generic stream checker applied to the lists. All 624 terminal
ceilings together need at most 8,114 bytes as a decimal list
since none exceeds the twelve-digit total. Count declarations
and proof terms separately.

For a compact build isolate the arithmetic definitions and their
soundness lemmas from the broad historical imports. Reuse the
same fold for every instance, aggregate the scalar checks by load
and keep the 8 MiB file limit in the final packing test. Recount
the actual top-level dependency union after integration. No size
pass follows from the list sizes alone.

### Memory

A concrete scheduling bound comes from the state keys of
[HighWalk](scripts/Uniform2754WorkerThreeHighWalk.cpp). At fixed
q, width and block, a continuation window has k+x+y+z ≤ q.
Each of x,y,z has one tag at zero and up to four at a positive
count, including the tags introduced by recursive transitions.
The initial marked rows with two tag options are a subset.
The transition replaces the counts by (s,c−s,x,rem), where
c = k+e+l and rem = min(y,q−x−c). Its sum is at most q.
The outgoing tag at c−s = 0 is zero and the rem tag is zero
when rem vanishes. Thus this domain is closed.

For n counts of which d are tagged, the size of this rectangular
enumeration subject to the sum constraint is

    K(n,d) = [z^q] (1+3z)^d / (1−z)^(n+1)
           = Σ_j choose(d,j) 3^j choose(q+n−j,n).

The factor for a tagged count is 1+4z/(1−z). The extra geometric
series is slack. Let M = K(4,3). Reserve two ordinary continuation
modes at the new block and three at the next including the
terminal starting case. The block lookup key outside the mode
is (k,x,tx,rem,ty,e,l), hence at most K(5,2) positions.
Process all rows with a common k,x,tx together. Every lookup
for those rows has those same three fields, and the continuation
table for the next block is read-only. Therefore only K(3,1)
positions per mode need be retained for this lookup, by setting
the remaining capacity to q for an upper bound. Discard this
panel after accumulating both ordinary modes and the starting
stage. Process one width at a time.

| q | M | Full lookup per mode | Panel per mode | Full bytes | Panel bytes |
|---|---:|---:|---:|---:|---:|
| 20 | 449,421 | 610,995 | 6,391 | 65,281,440 | 36,260,448 |
| 28 | 1,700,357 | 2,974,791 | 16,675 | 278,818,528 | 136,828,960 |

The last two columns price 5M + three lookup arrays at 16 bytes
per dyadic value as an example. They exclude rank and fee data,
keys, proof terms, allocation overhead and retained reductions.
The panel schedule needs a proof by backward induction on b
that every stored value bounds the continuation it replaces.
An evaluation retaining past panels would defeat the estimate.
Check process RSS on a full width at 28 and on the direct cells
below. Stay within 10 GB per isolated build and verify the
integrated peak separately under 24 GiB.

### Time

At 12–28 there are 5,355 cash cells. [Warm fold](WarmFold2752.md)
counts 114,761,670 packed products and 107,503,410 hot dots,
before the envelope and source checks. As a sensitivity test,
an hour for those cells would require 0.673 seconds per cell
on average and over 61,740 products or dots per second combined.
An hour for the high guard domain alone would require over 484
rows per second. These are throughput targets for a serial pilot,
not allocations or measured timings. There are also 624 ticket
inequalities and the computation of the continuations they use.

Start with q=28, k=0,9,13 on the direct side, including an
envelope case and a nonzero owner. For the terminal proof test
q=19 against the reference, then q=28 for one entire width,
including the final fee fold, transitions, all six updates and
the root. Record elapsed time, peak RSS and output size per
module. Split heavy cases only at proved fold boundaries.
Use the resulting measurements by load and width to estimate
the aggregate, including the setup and linking modules. Until
there is an integrated replay the ten-hour gate remains open.

### Terminal work at 20–28

Count the two sums in Run.line of
[HighWalk](scripts/Uniform2754WorkerThreeHighWalk.cpp). These
are upper counts on a dense schedule. They exclude the b = 7
fee computation, the root, coefficient generation, preparation
of marked rows and the cost of building or decoding packed
integers. Zeros or unreachable windows can save work.

There are two ordinary modes at b = 2 through 6, plus one
starting mode at b = 1 through 6. At b ≥ 5 both scale parameters
are fixed at (4096,1) and the kind is 4 independent of width.
The terminal end function is shared. Induct down from it to
share the ordinary continuations at 6 and 5 and the inner table
of the starting mode at these two blocks. The starting weights
still depend on width. Thus there are 2(3·3+2) = 22 ordinary
passes, 3·6 = 18 outer starting passes and 3·4+2 = 14 inner
starting passes per load. The root is handled separately.

For the inner sum freeze c, x, tx, rem and the rem tag.
The vector of continuation values at
(h,s,c−s,x,rem,t,tx,remTag) is common to **every** k,e,l
with k+e+l = c. Here h has two choices, s ranges from 0 to c
and t has at most four choices. Pad inadmissible positions with
zero. The rows of the matrix are the terms coefficients indexed
by k,e,l, adding duplicates at coincident destinations. The
factor base depends on the row and is applied after the sum.
For the outer sum freeze k,x,tx,y,ty. Take the vector of inner
answers indexed by e,l with e+l ≤ q−k−x. The rem tag is zero
if rem vanishes. This vector works for every z,tz since rem
depends only on y and the fixed data and indices. The matrix
rows are incoming coefficients. For a starting row the young
expansion has already summed over z,tz.

These facts allow the following scheduling change. Retain one
panel for a **fixed x,tx**, now including every k. At that panel
first fill the inner results grouped by c and then do the outer
sums grouped by k. The maximum panel size per mode rises to
K(4,1), for k,rem,e,l with only rem tagged. Keep the two ordinary
b = 5 arrays while running earlier widths serially. At 28 the
example cost of 7M + 3K(4,1) slots is 196,697,024 bytes at 16
bytes each, excluding matrices and scratch.

| Sum | Dense scalar terms | Separate dot products | Matrix times vector groups |
|---|---:|---:|---:|
| Inner | 38,133,832,128 | 368,428,404 | 9,380,820 |
| Outer | 30,067,509,672 | 197,085,096 | 9,768,120 |

To reproduce the counts, let g be two for a starting tag,
four otherwise and write f(x) = 1 for zero, g for x positive.
For each c,x with c+x ≤ q the inner group count is
f(x)(1+g(q−c−x)). Each group has choose(c+2,2) rows of
length 8(c+1). For each k,x,y with k+x+y ≤ q count f(x)f(y)
outer groups. Each has one starting row or 1+g(q−k−x−y)
ordinary rows of length choose(q−k−x+2,2).

For a nonnegative integer matrix A with n columns and vector v
choose a power of two P > n max(A) max(v), at least two. Multiply

    (Σ_{j,i} A[j,i] P^(jn+i)) (Σ_i v[i] P^(n−1−i)).

Every coefficient has at most n products, so none carries.
Digit (j+1)n−1 equals the requested dot product, since column
indices differ by less than n. For dyadics factor out a common
power of two from each operand, using the minimum exponent of
the nonzero entries and exact shifts. Handle all-zero operands
directly. Round the dot upward to 64 significant bits only at
extraction. The result is no larger than separately rounding
each product and sum upward. Indeed the latter result is a
representable upper bound for the exact dot, and rounding the
dot once takes the least such upper bound. This comparison
uses nonnegative quantities after the signed rank inversion.
Keep the integer fee ceilings in their original places.

A whole matrix product can be large. At c = 28 there are
435 rows of 232 columns before padding for the radix. Measure
the exponent spread and split by rows if necessary. Packing
the inner matrix can be shared at fixed kind, mode and c.
The ordinary incoming matrix at fixed scale, q−k−x, y and ty
can likewise be reused. The counts above do not imply a
speedup of the same ratio. A serial hour for all groups would
require about 5,320 group products per second before other work.
Check a kernel pilot before accepting this schedule. The
[batch checker](scripts/warm_batches_2752.py) compares 288 inner
and 234 outer extracted rows with scalar dots at q = 8 and 28,
using source coefficients and artificial continuation values.

## 5. Reproduction

From the repository root, with the replay logs of
[Four receipt](Uniform2754WorkerThreeFourReceipt.md#replay) in
walk.log and high.log and a writable temporary directory, run

    python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeSpill.py {9..28}
    python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeCheckSize.py {19..28} > size.log
    python3 -I -B docs/reduction/scripts/warm_inputs_2752.py walk.log high.log
    python3 -I -B docs/reduction/scripts/warm_plan_2752.py size.log walk.log high.log
    python3 -I -B docs/reduction/scripts/warm_batches_2752.py

The [plan checker](scripts/warm_plan_2752.py) also accepts no
arguments for the historical footprints, memory and published
counts, or just size.log for the additional lane comparisons.
