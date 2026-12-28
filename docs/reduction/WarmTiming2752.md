# Measured direct lane timings at 2,752

The serial isolated build at 37f74d84f2 completed all 29
synthetic lane modules. With the common kernel and import
probe the build reported 31 built, zero failed and zero
private-only imports. Sum the timings for the 29 individual
lane modules only.

| Measure | Result |
|---|---:|
| Elapsed time | 0.422 h |
| User plus system time | 0.358 h |
| Largest reported module RSS | 3.85 GB |
| Slowest three by user time | k=3,5,6 at 85,81,76 s |
| Generated module source | 510808 bytes |
| Common kernel source | 1584 bytes |

The elapsed total is about 25.3 minutes. The earlier
[projection](WarmProjection2752.md) gave 0.5545 h by volume
and 0.8003 h charging every batch in full. The largest module
by batch count, k=4, also passed a separate 35-check run at
3e7dca51ba in 103.09 elapsed seconds, 82.23 user seconds
and 15.34 system seconds with 3648651264 bytes peak RSS.
All 35 declarations in that run reported no axioms.
The measurements support keeping several batches per module
with sequential checking for this workload.

The schedule at 37f74d84f2 contains 614 batches and 4422
slices covering 944631630 fee slots and 104496100 dot slots.
The inputs have repeated digits and known totals. A full run
still needs production of the actual input words, the charge
comparison and the remaining proof imports. These figures
cannot establish the end-to-end time, size or memory gates.

For the exact source dimensions and synthetic totals use
`docs/reduction/scripts/warm_modules_2752.py` at 37f74d84f2.
It compares each generated file and the manifest without
writing anything by default. Each module imports just the
common WarmLaneKernel2752. The price input is reversed within
a slice as described in the [lane schedule](WarmLanes2752.md).
