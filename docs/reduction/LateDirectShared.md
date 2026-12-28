# O3 · Compute the pages once per load

Second estimate for the [finite sum](LateDirectClosedForm.md) at 2,752 bytes.
No page values need to be supplied. The time estimate concerns a component
of the calculation and does not establish the competition gates.

## Sharing the suffix

For b ≥ 2, replace the transition T_b for every width by its width-16
version. To see the direction of the comparison, divide each rate pair
by D = den(u,b). In a term of total degree d the d denominators cancel
the factor D^(n−d)/D^n in the row. Marked pairs are then independent of
width. By [Initial](../../src/Alias29ContactsInitial.lean) the fresh
coordinate at blocks 2, 3, 4 is

    (1 + 1/(c·(u−1))) / 4096       for c = 1, 2, 32 respectively.

It equals 1/4096 thereafter. All these coefficients are largest at u = 16.
The alphabet and starting slot agree across widths from block 2 on.
The kept and pooled sums have nonnegative coefficients, including the
pooled suffix after cancelling the prefix. The terminal invoices are
unchanged. Thus replacing all those operators simultaneously increases
the finite sum weakly. Blocks 0 and 1 retain their width-specific rows.

Compute the shared column backwards once per load, rounding each row
as in the first estimate (advance plus L, without significand rounding).
Memoize by state within a block. The three width-specific openings then
consume the same block-2 column. This computes the matrix expression
without storing recurrence data in the source. It still needs a sparse
matrix evaluation, not just a scalar operation at each date.

## Size against slack

[Exact comparison](scripts/late_direct_shared.py) against the 66 original
fees. A checkpoint rounds only block 2 upwards and can separate the suffix
check from the three openings. Its 27,778 entries use eight exponent bits
plus the stated significant bits less one. Hex digits exclude separators.

| Checkpoint | Hex digits | High ticks | Least slack in ppm, floored |
|---|---:|---:|---:|
| None | 0 | 652,781,403 | 8,201 |
| 8 bits | 104,168 | 654,544,028 | 5,144 |
| 7 bits | 97,223 | 656,565,225 | 871 |
| 6 bits | 90,279 | 660,227,209 | −4,363 |

The tightest passing cell is width 64, load 20. Six bits fail at width
64 and loads 18–20. The first option computes 1,413,618 rows across all
loads, down from 2,087,544 with separate widths through block 4.

## Timing harness

[The generator](scripts/late_direct_timing.py) takes an output directory
and a sample count. It selects evenly spaced fine rows in lexicographic
order at load 18, block 5. It packs the outgoing columns in reverse order
and page values in forward order, with 512-bit lanes. The largest page
entry times the column sum bounds every convolution coefficient, so no
carry enters the dot product. The generator checks this and each target
against the unbatched replay. [The evaluator](../../src/LateDirectTiming.lean)
checks the contractions, scaling and rounding. The input rates, row
weights, pooled tails and successor values are supplied for timing only.

## What the kernel timed

The [opening generator](scripts/late_direct_opening.py) pushes the opening
weights through blocks 0 and 1 in Python. It supplies the resulting
coefficient vectors to Lean. If p is the decoded block-2 column in units
of L, the three checks compare the respective fee numerator with

    L w T₀ T₁ p + (2L + 12) w (1 + T₀ 1).

Here 1 denotes the constant column. The extra L in the constant covers
the rounding to a multiple of L, in addition to the affine allowance.
The generator also checks this expression bounds its two-step replay.
The load-18 column contains 1,312 entries, or 4,592 hex digits.

Run `python3 -I -B docs/reduction/scripts/late_direct_probe.py OUTPUT`
from the repository root with the [replay prerequisites](Uniform2754WorkerThreeLate.md#6-reproduction-and-ledger).
Compare the four files with [the hashes](scripts/late_direct_probe.sha256).
The data and checks are separate modules to isolate kernel time from
literal elaboration. One isolated run, one thread, Lean 4.33.1, no private
imports, all four arithmetic theorems with no axioms, gave

| Load 18 | Data wall | Check wall | Check type checking | Larger peak RSS of the two |
|---|---:|---:|---:|---:|
| Three openings | 14.49 s | 7.49 s | 2.39 s | 536 MiB |
| 64 fine rows at block 5 | 11.53 s | 3.06 s | 0.410 s | 478 MiB |

At the sample rate, charging each of the 1,216,058 rows in blocks 2–9
as one such fine row costs about 2.16 h of type checking. Scaling the
opening checks by 27,778/1,312 gives about 51 s. These are extrapolations.
The sample mixes different active counts at one load and one block. It
does not measure rate construction, pooled tails, invoice evaluation,
state lookup, forming packed inputs, or the proofs relating those inputs
to the recurrence. Block 10 has no continuation. The literal data in the
timing probes would exceed the gates if replicated. The intended checker
must compute those inputs and share them. Passing the full time and
memory limits remains open.
