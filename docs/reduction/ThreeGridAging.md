# Age-dependent charges in the directed comparison

Take row 10, j=27, width 16 and degree ten. Use all [seven changes](ThreeGridChanges.md), direct service only and the [all-policy calculation](ThreeGridSix.md). Run `python3 -I -B docs/reduction/scripts/three_grid_aging.py` with the [word multiplier setup](ThreeGridMany.md).

| Activation rule | Ticks floored | μG |
|---|---:|---:|
| Original delay | 6259344510 | 1.457367 |
| Early merge, X=Y=1 | 7877135952 | 1.834039 |
| Early merge, X=Y=2 | 9390263792 | 2.186341 |

The booking is 9245999665 ticks, or 2.15275205 μG. **Even the common multiplier two is too expensive for this strengthened comparison.** The previous [3.20 crossing](ThreeGridReturn.md) used fewer opening terms. The first line concerns the actual proof price. The merged lines test uniform reactivation envelopes with the same first-arrival schedule as Return. They make no claim about physical reactivation or a schedule that excludes certain slots.

## Additional opening terms

Write r=28−u for the age of a departure at u. Continue to use the [pilot](ThreeGridPilot.md) common keys. For r≤9 the copy suffix doubles the difference, initially of magnitude one or two, to at most 512 through site 27 and at most 1024 at 28. Thus it never adds a projected flag, offers no final direct service and ends cold. The last direct flag and cold status give a common departure site. The key obtained by copying works for every contributing prefix of that trace. The fresh charge per prefix is at least 2⁻ʳ. The gone charge is 1/512 unless the lane begins at least twelve steps from u, in which case it is 1/1536. Use the smaller available charge. The lane start dates for A, B and C are 28, 32 and 36.

| r | Active coefficient already in prefix | Relative A,B,C coefficients |
|---|---|---|
| 0…3 | 1/512 | 0,1,1 |
| 4 | 1/1536 | 0,3,1 |
| 5…7 | 1/1536 | 3,3,1 |
| 8…9 | 1/1536 | 3,1,1 |

At ages 12…15 retain the single site at difference 1024 after orientation. There are at least floor(2ʳ/2049) such prefixes per earlier departure prefix. Another flag or alignment needs at least nine steps from departure and cannot reach the specified site within eight more steps, by the same interval exclusions as in Pilot. At 28 the prescribed site itself is neither a direct nor an outer flag. Its mass is at least 1/4096 and at most 1/2048 per departure prefix. The latter fits even the discounted gone rate. These exits are still in the oldest waiting cohort at the end of the directed recurrence. Multiply the existing idle factor 0.996 by 1/4096 for each selected active instead of removing that factor. Distinct groups use distinct last direct dates. The available old pool already uses this same terminal key. Ages ten and eleven contribute idle only.

## Keeping the calculation small

At the word starting at 20 the active count mixes ages 4…7. First deny A to that whole group. In a second run drop age-four active terms at their source. On this smaller family add exactly the colorings assigning A to at least one member of that group. Compute this difference on the same rounded prefix, before applying the forward minimum. It is a nonnegative coloring count times the prefix. Thus there is no subtraction of two independently rounded estimates.

The separate active counts for the last three words each fit in one base-16 digit. Older available labels use all three colors. Active named labels contribute C only, by the named B test on the forced strips. D has zero continuation at 28. Multiply each coefficient by the factorial of each color count once. Combine both families separately for each shape before running the same directed forward calculation as Six.
