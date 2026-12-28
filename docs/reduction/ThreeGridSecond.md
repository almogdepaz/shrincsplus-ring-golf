# Which early charges can occur?

**There are physical prefixes, but the row excess is not a necessary signer cost.** At aligned misses the current proof interface forces at least 16.91355 μG on a family without physical continuations, more than the 12.91891 μG shortfall in [Row](ThreeGridRow.md). This identifies a defect in using that lower bound to size a rebooking. It does not establish an upper after fixing the defect. The minima in the two calculations need not choose the same records.

## Two representative histories

Run `python3 -I -B docs/reduction/scripts/three_grid_second.py`. Take row 10, width 16, shape 2 and j=7 or 11. Write b=j+1. Set the target owner and turns to zero. Encode each original helper by owner times 2^b plus its b turns in order. Use one ordinary zero, the three role codes 514, 513, 513 and ten copies of 3·2^b. The ten inactive labels never reach an alias before the cut. The ordinary zero sends throughout. Give it target ranks through the preceding words and the following whole words for the last four slots.

| b | Target | Ordinary zero |
|---:|---|---|
|8|(0,0,3,6)|(0,0,4,5)|
|12|(0,0,4,8)|(0,0,5,7)|

These words have positive mass. This gives direct passes before j, then a lost comparison at j. No other original visits or sends there and the children do not cover both 2 and 3. Thus this is a genuine miss of the [original slot test](../../src/Uniform2754ChainThreeWords.lean). Give the roles next turns 0,1,0. Their sites at b+1 are 1028,1027,1026. The child pairs cover 4,5,6,7 and the near endpoint can take its required outward turn. These are possible local draws, without a claim that a particular signing key realizes all those draws. The inserted carrier and the encoded near path belong to the comparison.

## A second-word exclusion

For every shape at b=j+1 orient the target turn at j to zero. The encoded near path starts at relative site 1 at b. Far of generation zero starts at 1026 there. Far of generation one and middle are at 1028 and 1027 relative to the transported target at b+1, before subtracting the target turn at b. In particular after reduction the relative differences are positive and bounded as follows, for all subsequent turns.

* Encoded near stays between 1 and 2^(r+1)−1 at b+r through r=8.
* Generation-zero far is between 2 and 4 at b+1, hence at most 5·128−1 through b+8.
* Generation-one far and middle are between 2 and 8 at b+2, hence at most 9·64−1 through b+8.

Indeed the recurrence doubles the difference and adds at most one in absolute value. Reflection gives the negative intervals. No label can be centered or at an alias on b+4…b+7. It also cannot supply a grade-zero visit in that word. More generally a [now visit](../../src/Uniform2754ChainRepairPhysicalTiming.lean) has a marker generation a≤3 and site date at most b+8. The marker differs from the transported target parent by ±(1024+x) up to an offset of at most 15, with x between zero and 8. Subtracting the actual target suffix costs at most another 15. This is outside the intervals above. Thus [near](../../src/Uniform2754ChainRepairPhysicalNear.lean) at b+4 is false. This proves a second exclusion independent of the first-word A filter.

In the [lane rules](../../src/Uniform2754ChainRepairPhysicalPoolRule.lean), B at b<32 comes from a late visit or an idle label with next lane A. The latter contradicts [honesty](../../src/Uniform2754ChainRepairPhysicalPoolView.lean) at b+4 for all three roles. Every strip used in [Forced](ThreeGridForced.md) has only direct grade-zero records or empty finishes. It has no late visits. Consequently **any of these strips with a named role in initial B is impossible on the actual assigned paths**. The census interface can still require its cost because it forgets the individual sites. This conclusion concerns the identity of the paths assigned to a term, even if other paths of the same census are possible.

## Why retain the late alternative?

In either example let middle take two ones after its site 1027, reaching 13 at b+3. A suffix of seven zeros and a one then reaches 1280 at b+11. At slot three with generation seven the [target](../../src/Alias29PinSite.lean) at offset zero is 256−1−1024 modulo 2049, exactly 1280. The [amount](../../src/Alias29WaveExcess.lean) is four, leaving two after the subtraction in [options](../../src/Alias29PinFlexSelect.lean), equal to width seven. Thus this satisfies the first alternative of [kept](../../src/Uniform2754ChainRepairPhysicalPacked.lean) and fails now. This verifies only the local Visit, without asserting a complete repair. A sound refinement can distinguish the named B labels until after the first transition and require a late operation for each. A blanket deletion of B needs another argument.

## Measuring the impossible subfamily

Keep the Row calculation with the same degree ten, individual shapes and downward rounding. Split its g restricted active labels into h exits and g−h named roles. Of r restricted D assignments let i be named. Replace choose(g,r) by choose(g−h,i) choose(h,r−i) and sum over i. For y labels in B and z in C multiply by

    1 − choose(y+z−(g−h−i),y) / choose(y+z,y).

This removes precisely the assignments avoiding named labels in B. Repeat the forced minimization from these restricted nonnegative opening weights. This independently bounds what every policy must pay on the stated subfamily. It is not a subtraction of two minimized totals.

| j | Lower μG, truncated |
|---:|---:|
|7|3.25357|
|11|5.58501|
|15|3.24132|
|19|2.26745|
|23|1.39050|
|27|1.17567|
