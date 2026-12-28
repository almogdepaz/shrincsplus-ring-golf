# Closing the direct high-load bound at 2,752 bytes

The four physical inequalities below give, on paper,

    10^6 · largeBill (during deepRate) ≤ 520025277 / 2^20 < 495.934751 µG.

This is the deep high-load line of the [receipt](CandidateObligations.md).
The conclusion is conditional in Lean. The kernel cost estimate in §3
is a planning calculation, with the prefix fold the main risk.

## 1. Proof and inputs

Use the namespace of [Uniform2752LargeCut](../../src/Uniform2752LargeCut.lean).
Take A from [DeepFirstInterval §1](DeepFirstInterval.md), including the
compulsory arrival in the arrival cap. For q=29…45 cap centers at 33
initially, 18 at four and 12 at each subsequent four-turn boundary
through 44, and cap arrivals at 14 per block. Elsewhere take True.
A is a property of the draw, independent of which first date is tested.

By deepRate_eq and large_cut the only loads are 29…68, 29…72 and
29…73 at widths 16,32,64. The ticket probability is multiplied once
by W = 2^20 · 10^6 · npos k · Load.common k q · Load.unitCap k.
First dates are disjoint. For q≥46 use the entire regular event.
For q≤45 use union_split. Charge the complement of A once, retain
A for dates 0…35 and drop it on dates 36…43 by nonnegativity.

| Premise | Load and dates | Ticks | Proof | Independent calculation |
|---|---|---:|---|---|
| hs | q≥46, all dates | 5,284,316 | [Sweep](DeepSweep.md) | [positive brackets](scripts/deep_sweep_forward.py) |
| he | q≤45, 0…25 plus spill | 390,492,639 | [First](DeepFirstInterval.md) | [interval, early](scripts/deep_first_interval.py) |
| hm | q≤45, 26…35 on A | 9,286,386 | [Middle](DeepMiddle.md) | [geometry](scripts/deep_middle_guard.py), [interval, middle](scripts/deep_first_interval.py) |
| hf input | q≤45, 36…43 | included below | [joint census](DeepJointCensus.md) | [closing transition](scripts/deep_joint_census.py) |
| hf | q≤45, 36…43 unrestricted | 114,961,936 | [finish](DeepFinal.md) | [tables](scripts/deep_final_tables.py), [moments and rounding](scripts/deep_final.py) |

The census is an input to the fourth inequality, so it adds no fifth
charge. Its loss is included in both parts of the finish, 114,961,731
ticks for Guard and 205 ticks for the remaining label. Only the sum
comparison is used on dates 40…43. All charges use the physical loads.
There is no grouped-load selector assumption.

For the common inputs see [Large](Uniform2754WorkerThreeLarge.md)
and its [driver](scripts/Uniform2754WorkerThreeLarge.py), the
[First word and geometry checks](scripts/Uniform2754WorkerThreeEarlyCheck.py)
and the [prefix loss proof](Uniform2754WorkerThreePrefixFold.md)
and [driver](scripts/Uniform2754WorkerThreePrefixFold.py).
[DeepLargeReferee](DeepLargeReferee.md) and its [check](scripts/deep_large_referee.py)
audit the 3,852 ceilings including 816 zeros. Each proof note gives
its own reproduction commands.

Apply large_note A hs he hm hf. In ticks the sum is
5,284,316 + 390,492,639 + 9,286,386 + 114,961,936 = 520,025,277.
For the last comparison use

    495934751 · 1048576 − 520025277 · 1000000 = 464576 > 0.

## 2. Lean module plan

The following are proposed proof boundaries. Only linked Lean
modules are being cited as existing interfaces.

1. **Physical words and sites.** Prove the simultaneous site charge,
   guard separation, exact mask inversion and the common center-run
   transition. Prove the integer operator specification once with
   an explicit denominator. The checker computes rank histograms
   from the four alphabets and shares the resulting operators across
   widths and dates. Use positive schedules, so each upper rounding
   is monotone. Lower endpoints in the audits can be omitted.
2. **Sweep.** Instantiate the regular event comparison and evaluate
   78 pairs with eight brackets each. Sum by width and feed the
   three results to [sweep_row](../../src/Uniform2752LargeSweep.lean).
3. **First.** Prove the private-cell and near-endpoint decomposition,
   gap image bounds and matching inequalities. Compute the six
   near ages and default coefficients, then the two-vector recurrence
   with one permitted modification. Reuse it for both date ranges
   with the middle guard increments proved separately. Compute the
   common spill once per pair for he. Sum upper endpoints before
   applying the per-pair tick ceiling.
4. **Joint prefix.** Refine [PrefixBound](../../src/Uniform2754LatePrefixBound.lean)
   by filtering the terminal indicator on center count. Prove the
   pruned recurrence, weighted loss estimate and factor two from
   compatibility. Compute each layer in packed state order, merge
   equal destinations after per-edge ceilings and discard below the
   cutoff before the next reset. Prove the projection to
   [PrefixFoldMoments](../../src/Uniform2752PrefixFoldMoments.lean).
5. **Finish.** Prove inventory domination and the two stop inequalities.
   Compute the 45 word rows, terminal triangle, suffix counts and
   profile coefficients once per distinct input. Consume each joint
   output immediately, using a separate maximum for each of the two
   loss prices. Sum by label and round. Prove hf by summing the
   resulting date bounds over the 51 pairs.
6. **Assembly.** Clear positive denominators, check integer inequalities
   by kernel reduction, then use large_note and the constant comparison
   above. Keep these small sum lemmas independent of the evaluation
   batches. External transcript hashes are regression tests only.

## 3. Work, time and memory estimate

These are sensitivity estimates for an unshared implementation.
The hard gates are 10 hours, 24 GiB and 32 MiB for the whole project.
None of the following establishes a pass.

**State work.** Run the [sample](scripts/deep_large_work.py) from
the root with the prerequisites of the prefix driver.

```sh
python3 -I -B docs/reduction/scripts/deep_large_work.py
```

This instruments a temporary copy of the prefix evaluator. It
measures every width at loads 29,37,45 and dates 36,43. Across
18 rows there were 11,242,397 input states before pruning and
386,936,851 calls to the nonzero-rate part of the edge calculation,
including edges eventually priced at zero. The largest input
layer contained 375,187 states. The mean edge count times 408
is about 8.77 billion. Sampling endpoints can miss large interior
layers. Neither this extrapolation nor the largest observed layer
is an upper bound.

**Kernel time model.** For Sweep count 624 · (30·16 + 16·13 +
9·13²) = 1,378,416 possible input/output center pairs. For First
count (19,584 + 8,160) · (34·19 + 19·13 + 9·13²) = 66,974,016.
These are dense dimensions before mask, flag and modification
multiplicities. For a planning scenario use one aggregate operation
per Sweep pair and eight per First pair, assuming reuse of contracted
mask prices. This gives about 537 million operations besides the
prefix. For an aggregate operation count the update from a priced
matrix cell into the running vector, including exit bookkeeping.
The factor eight is a scenario for reachable flags and modifications,
not a proved limit. For a prefix edge include collection by key.

| Assumed kernel time per operation or edge | Sweep and First | Prefix alone | Combined |
|---:|---:|---:|---:|
| 1 µs | 0.15 h | 2.44 h | 2.59 h |
| 5 µs | 0.75 h | 12.18 h | 12.93 h |
| 10 µs | 1.49 h | 24.36 h | 25.85 h |

These rates are assumptions, not Lean timings. The model omits
building the rank and word operators, the interval sieve, terminal
tables, finish contractions, imports and structural proof checking.
Even giving the full 10 hours to the prefix alone requires roughly
4.10 µs per edge. At the middle rate the direct plan misses the gate.
An unrelated [kernel probe](LateDirectShared.md) timed 64 fine rows
at 0.410 seconds. Those rows perform different work, so that time
cannot calibrate a prefix edge.

**Memory and size.** A 64-bit key and a 320-bit weight occupy 48
bytes packed. At the observed maximum two such layers use about
34.4 MiB of payload. At an assumed 256 bytes per live entry they
use about 183.2 MiB. A dense First block with 34·19 pairs, 16 flag
states and four 1024-bit integers per pair adds about 5.1 MiB
of payload. These figures assume immediate collection and release
of previous layers. Retaining one 256-byte reduction result per
edge for even the largest sampled row (38,212,793 edges) would
use about 9.11 GiB before imports, allocation overhead or any
additional expression nodes. These are live-data models, not
measurements of kernel peak RSS. Even one packed maximum layer is
17.2 MiB. Embedding the intermediate layers is out of scope for
the size budget. Generate them from the recurrence in the checker.

**First timing experiment.** Isolate a packed one-date transition
on the width-16, load-29, date-36 row. Time the kernel comparison
with and without collection and measure peak RSS as the batch
doubles. Count rate construction separately. Check the same
numbers on a closing block and on one full First bracket. If
the prefix dominates, share identical initial layers for a fixed
width, load and cutoff up to the first date where reset, flag,
rank or final-date rules differ. Prove equality of the shared
layers before crediting any saving. No speedup is included above.
