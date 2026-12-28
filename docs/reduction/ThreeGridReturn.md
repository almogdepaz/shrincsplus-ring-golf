# The return-rate relaxation alone can defeat the pilot

For row 10, j=27 and width 16 the individual booking is 9245999665 ticks (2.15275205 μG). The [pair upper](ThreeGridPairs.md) gives every label released during sites d−11 through d−4 a factor four on reactivation in the word starting at d. **This relaxation is sufficient to miss the booking even with no pair service and the most favorable valid stopping policy.** The comparison below concerns an envelope. It does not give a lower bound on the cost of actual paths under the seven changes.

Run `python3 -I -B docs/reduction/scripts/three_grid_return.py`. Both columns are ticks, rounded down. A value below the booking in either column is inconclusive.

| Merge oldest group early | X | Y | Scale 1/2 | All policies |
|---|---:|---:|---:|---:|
| No |0|0|5537026821|5081643154|
| Yes |0|0|5811893289|5334450581|
| Yes |4|0|7620552707|6996080107|
| Yes |0|4|8842176881|8114799206|
| Yes |2|2|8223270928|7548098780|
| No |4|4|11017884018|10112802654|
| Yes |4|4|11505410226|10560868834|

The penultimate line changes only X and Y from the first line. Even without the early merge this gives 2.35457 μG against 2.15275 booked. With the merge the all-policy lower is 2.45889 μG. Neither of the two groups alone crosses the booking in this test.

## Isolating one rule

Start from the [direct-only prefix](ThreeGridRow.md) and [seven-change lower calculation](ThreeGridSilent.md). Keep downward rounding, the first-activation site rates, the marker sample at 12, the idle and active rates and the unchanged restriction to eligible atoms. The carrier enters at the cut. W remains empty. Relax only how the available activation pool is formed.

At the beginning of a word d, let u count unused or already released and available labels. Write z₀,z₁,z₂,z₃ for successive exit counts over the four most recent words, oldest first. These exclude exits already charged as active. The original calculation selects from u and then adds z₀ after the word. The comparison may merge z₀ into u before selection. Let n be the resulting number available. Choose a,i,j labels from n,z₁,z₂ respectively and enter a+i+j new labels in the exact same rank multiplier, with coefficient

    choose(n,a) choose(z₁,i) choose(z₂,j) X^i Y^j.

At the end of the word remove the entries from their own groups, age the remaining counts and append new exits. When z₀ was not merged, add it to availability after selection as originally. The last group z₃ remains unavailable. This permits comparing exactly the same positive schedule terms under several activation caps.

The pair upper uses the merged version with X=Y=4. Its site cap is at least the directed first-arrival rate. The retention of early sampling at 12 is conservative relative to the later sample in that upper. For an original assigned a role at 12 take no further events until sampling at 20. Such an inactive label is then in the older pool. Its marker bound there is 1/2048, above either retained rate at 12. Sampling the same three names gives the same denominator. The lower keeps a subset of direct service and terminal charges. The forced comparison uses only the zero-named-B terms and minimizes after contracting over reuse, as in [Forced](ThreeGridForced.md). The fixed-policy comparison uses the full scale-1/2 tables, with the late-mark test at the opening and the same downward prefix.

## Why four overcounts

For a release at site r with relative difference of magnitude a∈{1,2}, at v=r+h the unrolled relative site has magnitude between 1 and (a+1)·2^h−1. An alias has distance 1024. A unit release therefore needs h≥10, a double-unit release h≥9. Even at h=10 a specified site has conditional mass at most 1/1024. Above ten turns the cap is 1/2048.

A new stretch in the word uses an alias at v between d−1 and d+3. For z₂ the exit was in d−7…d−4. From a unit exit only r=d−7 and v=d+3 can work. From a double-unit exit only the first two release sites can contribute. Nevertheless the factor four admits every pairing of those four sites with the whole word. For z₁ a gap of at least eleven is often already available, yet the same factor is applied. At d=20, for example, a release at 16 cannot reach an alias anywhere in the word. An exit at 9 and an alias at 22 give a gap of thirteen, for which four times the base rate is at least four times the dyadic cap.

Retaining the exit site and distinguishing unit departures from double-unit singleton sends would let the multiplier use these tests before combining arrival times. No improvement of the stopping policy can remove costs caused by this prefix relaxation alone.

## Common multiplier at the booking

Use `python3 -I -B docs/reduction/scripts/three_grid_return.py --threshold`. Merge z₀ as in the upper. Set X=Y=ρ. The all-policy comparison, retaining degree ten, crosses the booking **between 3.200265 and 3.200266**.

| ρ | Directed ticks, floored | Difference from 9245999665 |
|---:|---:|---:|
|3.200265|9245999146|−519|
|3.200266|9246000694|1029|

Every multiplier enters the prefix with nonnegative coefficients after the rank sum. Downward rounding, the forward linear sums and the forced minima preserve monotonicity. Thus 3.200265 suffices for this lower test. The bracket locates the crossing of the rounded calculation. There need not be an input giving equality to the tick. A bound below the crossing does not guarantee the upper fits.

For a pointwise sufficient criterion in this comparison let α(v) be [Pilot](scripts/three_grid_pilot.py)'s first(v) at alias site date v. An arrival at the first slot of a word uses v=d−1. For each of the two signs the allowance is ρ·α(v) **before** the factor one half for the specified turn. Apply this to every chosen member of z₁ and z₂, retaining the subset coefficients. The benchmark applies to product bounds conditional on the preceding releases. An unconditional mean over those labels or over target tapes need not give a product bound.

Over v=7…27 the smallest α is 14/(15·2048) at v=11. A date-independent allowance of 2.986914/2048 per specified site, or 1.493457/2048 after the turn, is therefore sufficient in place of the date-dependent schedule. The sharper allowance at v is 3.200265·α(v). This is the threshold for the retained comparison, not for a different choice of first-arrival rates or the full upper calculation.
