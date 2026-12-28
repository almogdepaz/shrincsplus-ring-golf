# A uniform floor for the pilot

For row 10, j=27 and width 16, no stopping policy in the current Menu can meet the individual booking on the retained [pilot](ThreeGridPilot.md) family. The row test still permits redistribution. This is a cost of the proof interface only.

Run `python3 -I -B docs/reduction/scripts/three_grid_forced.py`. The prefix is the pilot with a common cold key rate 0.96/2049. The script checks that stronger inequality against the same finite list of departure ages. It separates the three shapes before minimizing.

| Shape | Lower ticks, floored |
|---|---:|
| 0 | 2270776682 |
| 1 | 1831684847 |
| 2 | 5444709673 |
| Sum before flooring | 9547171203 |
| Booking | 9245999665 |

The total floor is 2.222874 μG against 2.152752 μG booked.

## Forced records

Fix one shape, a pair of ribbons with k centers, a fresh runs and i survivors, a positive rank row with d holes, and a next census. Retain only k+a+d≤15. Follow the holes in order in [Leg.valid](../../src/Uniform2754ChainRepairPhysicalFold.lean).

* When the feasible singleton test and stop at zero both hold, use the ordered record with empty lists, length one, current quota and current assigned count. Its route finishes with an empty bag. This costs one and adds no name.
* Otherwise quota is positive since zero quota forces the feasible stop. Use the allowed direct record on a fresh label. This costs one before reuse and assigns one name.

These alternatives use the same test as strict direct admissibility. The resulting number m of direct records depends on the counts, mask and policy but is independent of label identities and their later lanes. All m records have early grade zero. Retain reuse at 1/512 even when the last block permits more.

## Contract before minimizing

Let W(k,n,x,y) multiply the continuation at source census (k,n,x,y,0), initially by the pilot color sum. Fix next census (i,B,C,0,0) at block 28 or (i,0,C,0,0) at block 32. Write e=k+a−i and L=512 or 256 respectively. For each mask and ribbon pair use the minimum over 0≤m≤d of

    Σ_j (C)_j Σ_r choose(m,r) choose(e,j−r) / (512^r L^(j−r))
          · W(k,a+m,B,C−j) .

Here (C)_j is falling factorial. At block 32 replace the last two arguments by C−j and 0. Impossible terms vanish. In particular the minimum is outside both sums. The policy sees the next census, not a choice of reuse lanes.

Indeed, partition the a+m source A labels in fixed order into a runs and m direct names. Choose r positions of the latter for return to B, and assign j−r departures to B. Use the remaining labels exactly as in [the empty-mask construction](ThreeGridEmpty.md#1-a-floor-for-every-binbound). The rolling coefficient supplies the departure choices and the falling factorial. The marker subset contributes distinct strips by the return positions. Ribbon pairs and masks remain distinct, and the stamp factorials for empty and singleton lists are one. Thus the only run denominator is a!, as in the empty case. These strips are required by BinBound for each source assignment. The displayed minimum is valid even allowing a different decision for each ribbon pair.

Multiply by the run and rank coefficients. The minimum now depends only on the counts, so rank rows with the same number of holes can be added. The result is a nonnegative W for the next block. Repeat once, then contract with the complete endTable at 36. All contractions after the downward-rounded prefix use integer common denominators.
