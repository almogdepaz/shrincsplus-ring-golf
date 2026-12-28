# Exact rolling with full band enumeration

[byGrid](../../src/Uniform2754ChainThreeGrid.lean) takes [Menus](../../src/Uniform2754ChainThreeProfilePrice.lean) as an argument. Each [Menu](../../src/Uniform2754ChainThreeCatalog.lean) supplies its own policy and table with a BinBound proof. Consequently there is no unique continuation at a given load. The following is a paper construction of two specific tables. The arithmetic is exact for these tables. No claim of minimality or formal verification is needed for the comparison.

## Reproduction

From a checkout with the Lean source files and the scripts run

```
python3 -I -B docs/reduction/scripts/three_grid_exact.py 5 28
python3 -I -B docs/reduction/scripts/three_grid_exact.py 5 28 --immediate
python3 -I -B docs/reduction/scripts/three_grid_exact.py 15 4 --all > /tmp/three-grid-full.csv
python3 -I -B docs/reduction/scripts/three_grid_pooled.py /tmp/three-grid-full.csv
```

The first two commands print H,b,K,A,B,C,D,numerator,denominator for every census of total at most H. The third covers all H from 5 through 15 and dates from 32 down through 4. It reads the wave caps from HEAD and the alphabet from the working tree, so use matching revisions. The final command applies the [pooled prefix upper](ThreeGridPooledPrices.md) and rounds outward. It prices the proposed changes to the book, which still require Lean work. The exact continuation alone does not establish a cap for the original prefix.

The third command emits 432,432 lines including explicit zeros, without a header. With LF line endings its SHA-256 is `d5d001d8e5f18b42febfedd86c5e191d223a0142785e2ec504e0ae5d578bb167`.

## Policy and supply

Take H=i+5, q=H, f=[waveAt](../../src/Uniform2754ChainThreeExternal.lean) i and g=H+1. For every choice of date, suffix demand, slot and assigned count the policy always returns none. The [stop wrapper](../../src/Uniform2754ChainRepairPhysicalStrategy.lean) still stops at quota zero. A row starts with n participants or already assigned labels and adds disjoint sets. Thus it spends at most H of its H+1 budget and never reaches the forced stop at budget zero. This gives a particularly simple enumeration of [schema](../../src/Uniform2754ChainRepairPhysicalSchema.lean).

* Evaluate [quota](../../src/Uniform2754ChainRepairQuota.lean) using the packed [cap](../../src/Uniform2754OrdinaryGapLimits.lean), [window](../../src/Alias29WaveSpan.lean), longGoal through date 34 and threshold at 35 and 36. At H=5 with n=0 the two four-tuples at 28 and 32 are (493,494,496,497) and (498,499,487,492).
* For positive quota, [strict](../../src/Uniform2754ChainRepairPhysicalChosen.lean) permits a direct record using one available name at grade zero. Alternatively start at grade j=1. With positive remaining quota G require j below cut and G≤H c for c=2^(9−j)−2^(9−cut). Take m names from zero through min(available,⌈G/c⌉). Continue one grade higher with max(0,G−mc). At zero quota the only possible finish has an empty packet, costing one. This applies also to zero initial quota. Disjointness and the available count ensure the grade increments even for the last group.
* For a group of size m at slot d split r returned and m−r idle. Use [tariff](../../src/Uniform2754ChainRepairWindow.lean) at date b+d, input one, on each member. Multiply by 1/(r!(m−r)!) from [splitMarks](../../src/Uniform2754ChainRepairPhysicalSplit.lean) and perm. The group adds m marks and r returns. All m are early exactly when j=0 or d+j+2≤4. Multiply the groups, processing holes in increasing order with the updated assigned count.

For the rank part fix k centers and a fresh slots. For each target word and subset F of required failures, take the two linear survivor polynomials in the [direct calculation](ThreeGridDirect.md). A departure or visit on F is forbidden. On follows and sends the helper must lose all comparisons in F, with the whole helper word drawn once. An entry makes no bid. Take the product of powers k and a and average over the target. Invert over supersets to recover each exact [holesRow](../../src/Uniform2754ChainRepairPhysicalRankMean.lean). Divide by a!. The zero-mask coefficient vector is checked against direct and the sum over masks and survivors against 6^a/a!. The packed lanes are safe because every partial inversion restricts the event on some subset of slots and leaves nonnegative coefficients bounded by the unrestricted total.

For each shape (k,a,i,m,e,r), sum the rank coefficients at i survivors times the corresponding group products at m marks, e early and r returned. Use this same nonnegative number for every next census. To see [BinBound](../../src/Uniform2754HighLoadCarrierSupply.lean), fix the incoming assignment and a family of bins with distinct anonymous strips. The two ordered run ribbons give the run vectors counted in the two powers. Every remaining label is dark. Rank averaging is invariant under relabeling and the mask fixes the exact hole list. A dark label receives at most one grade since each group is disjoint from all previous assignments. The sequence of group sizes with return splits, including zero groups, and the direct or ordered choice at each hole determine the sketches, split sizes and all fee factors. Thus two bins with the same enumerated data have identical strips. Each term has exactly the [binMass](../../src/Uniform2754HighLoadCarrierBins.lean) divisors above. Forgetting compatibility with the next census can only add terms. In particular this calculation does not impose an extra ban on activation after a hole.

With `--immediate` use the archived low-load policy some 0. The only record on every hole is an immediate empty finish as in the pooled prices note. Use R(k,a,i)/a! for its supply with no marks. This retains the fresh factorial that the conservative fallback dropped.

## Rolling checks

Start with the same exact [terminal calculation](scripts/three_grid_stop.py) at 36. The reference implementation uses [changed and admissible](../../src/Uniform2754HighSourceRollingBlock.lean), [weight](../../src/Uniform2754HighSourceRollingPools.lean) and [roll](../../src/Uniform2754HighSourceRollingRecurrence.lean) directly. For next census (i,A,B,C,D) choose j,u,v from B,C,D. Put h=j+u+v. A shape as above requires 0≤h−r≤k+a−i. Its contribution is the next price times its supply times

    h! choose(B,j) choose(C,u) choose(D,v) 3^(−v)
      · choose(k+a−i,h−r) / L^(h−r),

where L=256 at 32 and 512 otherwise. The resulting census is (k,a+e,m−e+A,B−j,C+D−u−v), moving B−j into the third coordinate at 32. Conservation permits skipping total degrees above H. The accelerated version clears denominators and groups by (i,h) before multiplying. For H=5 every rolled entry is checked against the reference.

At H=5, b=28 there are 75 positive entries among 231 with K≤2 in the full enumeration. The following displays rounded values at B=C=D=0. The first full entry equals the [separator](scripts/three_grid_separator.py) straight contribution as a rational number. The remaining straight contributions are only selected positive paths. The script checks the stronger direct lower bound through degree H for K=1,2.

| K | A | Straight | Full enumeration | Immediate |
|---:|---:|---:|---:|---:|
| 1 | 0 | 2.979807e−18 | 2.979807e−18 | 3.469913e−13 |
| 1 | 1 | 5.959614e−18 | 5.024317e−14 | 5.006910e−11 |
| 1 | 2 | 5.959614e−18 | 4.912305e−12 | 7.177382e−10 |
| 2 | 0 | 6.335637e−15 | 2.113168e−14 | 4.387096e−12 |
