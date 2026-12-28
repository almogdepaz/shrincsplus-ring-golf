# A common radix for the warm direct calculation at 2,752

Use [Warm series](WarmSeries2752.md) with upper bounds in place
of exact prices. The consumer needs total ≤ values as in
AnyQ28Load.totals at 1ecf9bd5. Keep the actual price comparison
at loadVia. An upper estimate that misses it must be tightened.

## Three block shifts

In each rectangle start with the **raised** nonnegative A and B
and the **finished** nonnegative dual G. In particular, finish
all rise, maximum, truncated subtraction, bucket and count choices
before rounding G. For a common shift d ≥ 0 within a block replace
each x by ceil(x/2^d). Zeros remain zero. Take separate shifts
a,b,c for the three blocks. Compute the series and dot using these
integers and multiply the scalar by 2^(a+b+c). Every monomial
is nonnegative and linear in each of the three blocks. This proves
the upper bound without any cancellation estimate. One may split
a block only along complete subproducts with a common restored
scale. Do not round a positive input to zero.

**Fixed radix.** Take d = max(0, maximum bit length − 170)
in each block. Every rounded entry is ≤ 2^170. For a single fee
digit at p,y,s the sum of multipliers is bounded by

    K(p) = Σ_{a=0}^p Σ_{h=0}^a Σ_{r=0}^h h↓r choose(p−a+r,r).

Indeed i is fixed by y,h,r and t=p−a+r. Dropping the remaining
guards only increases this bound. K is increasing by termwise
comparison, and K(28) = 2254367050703752429882853618980.
With at most M = 1653000 output positions per rectangle,
M K(28) < 2^122. Every coefficient of the reversed dot, including
off-center ones, is ≤ M K(28) 2^510 < 2^632. This also bounds
the pre-dot products and accumulator. The L update by itself
is bounded by 2^170 times the same combinatorial sum, since a
fixed d,t,h contributes a subset at p=d+t. Thus 640 bits
suffice throughout, without widening. Use this width only for
the nonnegative packed recurrence and the final dot. Prices
and raw menus still require their original precision.

**Relative guarantee.** Alternatively take d = max(0, minimum
positive bit length − w), zero for the all-zero block. For
positive x, rounding back inflates it by a factor ≤ 1+2^(1−w).
The scalar inflation is at most (1+2^(1−w))³. At w=64 the
relative excess is below 3.26·10^−19, at w=65 below 1.63·10^−19.
Use actual post-rounding maxima to select a radix. If the three
maxima are bounded by 2^a, 2^b, 2^c, then 122+a+b+c bits suffice.
Use nonnegative exponents. There is no uniform 640-bit conclusion
for this choice. A small minimum may call for a separate block.

## Measured slice and sensitivity

Run `python3 -I -B docs/reduction/scripts/warm_round_2752.py`.
The [check](scripts/warm_round_2752.py) reconstructs the two
coefficients of WarmDirectCash2752 at 02c82d5b7e. It uses
q=28,k=13,m=1,v=15,s=4 and all p,y. It rounds both flags
together, and the two output weights together. Both exact
coefficients have 6584 bits. The sample dot bound uses the
sum of all fee coefficients times the maximum dual entry.

| Shift choice | A,B,G shifts | Fee bits | Dot bits | Larger relative excess below |
|---|---|---:|---:|---:|
| maximum minus 128 | 1115,1147,4119 | 196 | 323 | 0.00654 |
| maximum minus 160 | 1083,1115,4087 | 260 | 419 | 9.33·10^−13 |
| maximum minus 170 | 1073,1105,4077 | 280 | 449 | 5·10^−16 |
| minimum minus 64 | 1051,1061,4040 | 346 | 552 | 1.01·10^−26 |

The last column is empirical for this slice. In particular 128
bits at the maximum loses substantial precision. For a full
rectangle check the scalar price and increase precision as needed.

At 80 bytes per digit the multiplication-only CPU sensitivity
from Warm series falls to (3141986910·0.078751 + 290953850·0.199783)
·80/(4·2^20·3600) = 1.619 hours. The longest single packed operand
is about 127 MiB. This still excludes data generation, setting the
scales, dual construction, kernel overhead and all other proof work.
The word shift is common so a packed fee can enter its dot directly.
