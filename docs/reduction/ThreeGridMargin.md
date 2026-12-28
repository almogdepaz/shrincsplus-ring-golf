# Row cost of the direct witness

**Decision.** The [direct witness](ThreeGridDirect.md) alone exceeds row zero's reserve. It consumes about 23.4% of the reserve **plus debits** available in [byGrid](../../src/Uniform2754ChainThreeGrid.lean). This leaves room for other charges. It neither forces rebooking nor certifies closure. The figures are lower bounds on the original grid evaluated at the positive replay, with a different opening discussed below.

## Physical interpretation

The middle helper's early visit is compatible with its later marker. For instance take j=27, target owner zero with all zero turns, and the same helper owner with sixteen zero turns. Give it the 13-bit suffix representing 5125. Its leading bit is one, so the helper visits the sibling at 16. At 29 its relative site is 5125 mod 2049 = 1027, the required middle marker. At 28 its relative site is 513, so it neither visits nor sends at 27. The earlier matching sends and visit can therefore be retained. This is a statement about a physical path, without assuming success of the entire game.

The excess here depends on an additional assignment. In each term the near endpoint enters A. The proposed [tighter Opening](ThreeGridOpening.md) removes that assignment by honesty for a released endpoint, or by the common-child transfer followed by honesty for an unreleased one. Thus every reported term disappears, including terms where the middle helper made the early visit. Eliminating the middle prefix itself would need a different argument. This calculation gives no lower bound on the amount needed after the change.

## Row zero

All amounts are in μG. The [invoice](../../src/Uniform2754ChainThreeInvoice.lean) gives reserve 11489/2³² ≈ 2.674991265e−6 and summed debits 7.154602951e−5. Apply the positive part **inside** the cell sum.

| Quantity | μG |
|---|---:|
| Cubic excess from the witness | 1.499011615e−5 |
| Additional DirectFix excess | 2.375351973e−6 |
| Total excess from the witness | 1.736546812e−5 |
| Reserve plus debits | 7.422102077e−5 |
| Remaining after just this witness | 5.685555265e−5 |

All fifteen row-zero cubic cells and the three other cells with positive excess are shown. A zero here says only that this test did not establish excess.

| Route | j | k | Booking | Witness | Excess |
|---|---:|---:|---:|---:|---:|
| DirectFix | 7 | 0 | 9.536743164e-07 | 9.841394312e-07 | 3.046511478e-08 |
| DirectFix | 18 | 0 | 9.536743164e-07 | 1.80912656e-06 | 8.554522436e-07 |
| Cubic | 19 | 0 | 1.304317266e-06 | 3.756275127e-06 | 2.451957862e-06 |
| Cubic | 19 | 1 | 6.961636245e-08 | 2.136326288e-07 | 1.440162663e-07 |
| Cubic | 19 | 2 | 6.98491931e-10 | 1.767147276e-09 | 1.068655345e-09 |
| DirectFix | 22 | 0 | 9.536743164e-07 | 2.443108931e-06 | 1.489434615e-06 |
| Cubic | 23 | 0 | 1.012580469e-06 | 4.932843834e-06 | 3.920263365e-06 |
| Cubic | 23 | 1 | 5.308538675e-08 | 2.640850958e-07 | 2.10999709e-07 |
| Cubic | 23 | 2 | 4.656612873e-10 | 1.969114247e-09 | 1.50345296e-09 |
| Cubic | 25 | 0 | 1.217704266e-06 | 1.318729812e-06 | 1.010255455e-07 |
| Cubic | 25 | 1 | 6.332993507e-08 | 6.97150218e-08 | 6.385086729e-09 |
| Cubic | 25 | 2 | 6.98491931e-10 | 5.075273316e-10 | 0 |
| Cubic | 26 | 0 | 1.579988748e-06 | 3.480202524e-06 | 1.900213776e-06 |
| Cubic | 26 | 1 | 8.195638657e-08 | 1.834813034e-07 | 1.015249168e-07 |
| Cubic | 26 | 2 | 6.98491931e-10 | 1.328704161e-09 | 6.302122301e-10 |
| Cubic | 27 | 0 | 1.09593384e-06 | 6.935992043e-06 | 5.840058203e-06 |
| Cubic | 27 | 1 | 5.70435077e-08 | 3.653374048e-07 | 3.082938971e-07 |
| Cubic | 27 | 2 | 4.656612873e-10 | 2.640864319e-09 | 2.175203032e-09 |

## Scope and reproduction

Run `python3 -I -B docs/reduction/scripts/three_grid_margin.py`. Cell lines give i,j,k, booking, witness and excess. Budget lines give row, reserve, debits, cubic excess, total excess and remainder. Rows 1 through 24 all have zero excess from this witness, so each retains its entire allowance in this test. All comparisons use fractions.

Use b=4⌈(j+1)/4⌉ throughout the prefix argument and K=1+[j+1=b]. Require departure d to precede the word containing j. Where the prefix floor at j+1 vanishes, count nothing. The earliest nonzero cut is 8. The rank law for every added continuation word before 28 is middle. For each such word take only the empty deficiency mask, constant marker choice and zero returns. Thus sum D_middle(K,A,i) times the next continuation at (i,0,0,0,0) over survivors i. At 28 use the direct T* formula, allowing arbitrary incoming center count. At cuts already equal to 28 the script cross-checks both prefix and continuation against the original calculation.

This tests the same census and a restricted part of its price across both routes. Other census entries, earlier returns, omitted histories and nonempty deficiency masks can increase the price.
