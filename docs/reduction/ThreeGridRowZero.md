# Row zero cannot close at the unrestricted replay price

**Paper counterexample.** The single cell (i,j,k)=(0,27,0) costs more than its booking plus the entire [byGrid](../../src/Uniform2754ChainThreeGrid.lean) row allowance when using the original Opening and positive replay continuation. This strengthens [the first witness](ThreeGridMargin.md). An upper bound within this allowance is impossible for that price. The conclusion applies also to any nonnegative continuation with T₂₈(1,2,0,0,0) above 2.758324·10⁻¹². The exact restricted direct contribution is about 3.078694·10⁻¹².

This concerns the cost of a certification method. It gives no lower bound on physical occurrence or on all admissible Menus. The [proposed narrower Opening](ThreeGridOpening.md) removes the near A assignment required here. The ordinary label below also ends only two sites from the target, so the same small-distance exclusion applies to it.

## Change one ordinary label

Keep [the direct prefix family](ThreeGridDirect.md) at j=27, including the three shapes, marker cylinders, inserted center, priority rule for early visits, and near A. There is exactly one ordinary label outside the three roles. Instead of following the target to 28, let this label

1. start at the same owner and follow through turn 25 inclusive,
2. take the opposite turn at 26,
3. take the same turn as the target at 27.

The label offers all the earlier sends as before and freely visits the sibling at 26. To check the miss at 27, orient the frame so the target takes zero on that turn and translate the common site before turn 26 to zero. If the target takes bit x at 26, the target sibling at 27 is 2x+1. The helper's two possible children are 2(1−x) and 2(1−x)+1. Neither is the sibling. The chosen child differs by ±2 from the target child and its children miss both children of the sibling. Thus this label adds no visit, send or child coverage at 27. The other labels still satisfy the original miss test. There are no restarted slots before the cut.

The label ends cold. Its basic guide permits A, and [the rate](../../src/Uniform2754ChainThreeTight.lean) in the chosen trace counts at least one seed prefix for the fixed key, giving the same 1/(w·2²⁸) lower bound as before. This makes the census K=1,A=2 instead of K=2,A=1. The [factorial](../../src/Uniform2754ChainRepairPhysicalFactorial.lean) doubles. The two terms are disjoint by the hot bit.

For independent middle words X (target) and Y (ordinary), let p be the probability of Y≥X on digits 0,1,2 and Y<X on digit 3. Let q be the probability of Y≥X on digits 0,1 alone. The old rank test had probability p≈0.0810363861 and the new one has probability q≈0.2650691443. All early departures used for the improvement are in earlier words. The gain q/p therefore multiplies the entire prefix lower bound L, even conditional on the target turns. The new term is

    2 (q/p) L T₂₈(1,2,0,0,0).

## Numerical size in μG

Run `python3 -I -B docs/reduction/scripts/three_grid_row_zero.py`. It checks the two frame cases, counts rank pairs directly, cross-checks the packed word coefficients by ordinary polynomial multiplication and sums both return cohorts with the combined factor choose(3−i,r) choose(i−k,s) (r+s)!. Here i and k are survivor counts after the first and second words. It uses the same direct atoms and guard as the first witness. The strict inequality for width index zero uses fractions and the new term alone.

| Width index | Booking | First term | New term | Combined excess |
|---|---:|---:|---:|---:|
|0|1.095933840e−6|6.935992043e−6|8.406479401e−5|8.990485221e−5|
|1|5.704350770e−8|3.653374048e−7|4.427919392e−6|4.736213290e−6|
|2|4.656612873e−10|2.640864319e−9|3.200749274e−8|3.418269577e−8|

Date 27 alone has summed excess at least 9.4675248195e−5 μG against 7.4221020771e−5 μG of reserve plus debits. This leaves a shortfall exceeding 2.04542e−5 μG even before other dates. When combining with the earlier scan, replace its date-27 entries to avoid counting the first term twice.
