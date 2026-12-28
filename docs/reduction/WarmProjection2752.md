# Arithmetic projection for the 29 direct modules at 2,752

For the [reduced rectangles](WarmLanes2752.md), budget **0.55
thread-hours by volume or 0.80 charging every batch as full**
for packed multiplication and dots, including one load per module.
The projection is below four hours for this component. The rest
of the direct proof has not been timed.

## Calibration

WarmBatch2752 at 879f715885 passed in isolation with two modules
built, zero failures, zero private imports and no axioms in check.
The test uses 640-bit digits, ten fee products and a middle-digit
dot on each of eight 32768-slot rectangles. All eight also passed
a separate Python evaluation. The synthetic inputs have repeated
coefficients. The time includes construction of those inputs.

| Run | User s | Elapsed s | Max RSS |
|---|---:|---:|---:|
| Module | 3.37 | 9.37 | 2420604928 bytes |
| Probe import | 0.41 | 4.91 | about 655 MB |
| Difference | 2.96 | 4.46 | about 1.77 GB |

The module used 1.80 system seconds. Treat the probe import as
an approximation to setup. The two RSS peaks occur in different
processes, so their difference is only a sensitivity estimate.

## Schedule

In module k take all q≥max(12,k) through 28 for the k-dependent
lanes. In module q also take the shared lanes for that load once,
after summing the corresponding dual prices over k. This avoids
a separate import per load for the shared part.

Split each rectangle into contiguous groups of complete (s,rear)
lanes. Each lane contains every p, first key and y slot of that
rectangle. A t product uses only the active prefix of these lanes,
renumbered from zero in each group. Front exponents cannot spill
into the next rear lane by the degree bounds. Thus truncating B
at lane boundaries and taking a local reversed dot is exact.
Each group has at most 32768 slots. Accumulate groups into proof
batches with at most eight dots and at most 80 nonempty t products.
End the batch before either limit is exceeded.

Run `python3 -I -B docs/reduction/scripts/warm_projection_2752.py`
for the [per-module projection](scripts/warm_projection_2752.py).
It checks both volume sums after slicing and prints all 29 rows.
For module k let F,D be its fee and dot slots, b its batch count,
and x the larger of F/2621440 and D/262144. The sensitivity model
uses 0.41+2.96x user seconds and 4.91+4.46x elapsed seconds.
For full-batch pricing use b in place of x. No parallelism discount
is taken in thread-hours.

| Quantity | All 29 modules |
|---|---:|
| Fee slots | 944631630 |
| Dot slots | 104496100 |
| Group dots | 4422 |
| Batches | 614 |
| Sum of x | 415.628 |
| User hours by volume | 0.345 |
| User work by volume plus 29 elapsed loads | 0.381 h |
| Elapsed hours by volume | 0.5545 |
| Elapsed hours counting every batch in full | 0.8003 rounded up |

By volume the peak module is k=3 at 79.64 user seconds and
124.29 elapsed seconds. By full batches k=4 takes 35 batches,
161.01 elapsed seconds. Repeated front construction at splits,
radix shifts, real row generation and retained proof terms may
increase these figures. About 3.20 thread-hours remain under
the full-batch model for the other warm obligations.

## Memory test still needed

Use separate closed declarations at batch boundaries and check
an actual multi-batch module for retention. A 6 GB lane cannot
hold 35 independent copies of the measured working set. Two
retained increments on the baseline suggest about 4.2 GB,
three about 5.95 GB before allowing for other imports. If the
working set grows, split further and charge actual load cost.
At one fresh process per batch, 614 full runs at 9.37 seconds
would take 1.60 thread-hours before the other work. This is a
fallback sensitivity, with additional source and import costs.
No pass of the memory or artifact gates is implied.
