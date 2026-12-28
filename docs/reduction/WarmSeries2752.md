# A coefficient formula for the direct warm subtotal at 2,752

The two isolated probes rule out individual proofs per sweep.
This plan uses 357 scalar checks, one per (q,k) on loads 12–28.
It still needs large intermediate products. The timing budget below
is conditional on a new kernel benchmark.

## Measurements

Here a sweep fixes q,m,k,s,v,n and takes all p,y. Both probes used
28,1,13,4,15,0, with 157 fee products and 200 output coefficients.
Both isolated builds reported two modules built, zero failed, zero
private imports and no axioms in check.

| Probe | Commit | Elapsed seconds | User seconds | Peak RSS bytes |
|---|---|---:|---:|---:|
| WarmDirectPanel2752 | d2cec54cfb | 8.21 | 3.04 | 784695296 |
| WarmDirectCash2752 | 02c82d5b7e | 15.03 | 7.71 | 839647232 |

The second includes 112 hot dots and both billing coefficients.
At v=15 all positive j bills vanish. Neither probe includes the
below-cap envelope, the menu proofs or the actual cohort readout.
The first module's peak footprint was reported separately at about
1.5 GB. At these module times the 1796730 sweeps of
[Warm fold](WarmFold2752.md) project to 4098 or 7501 serial hours.
Both figures charge setup repeatedly. Weighting the first timing by
114761670/157 products gives 1667 hours.

## 1. Convert all fee widths to one product

Fix q,k and write n=q−k. Use t=e−s for the number of unmarked rear
slots. Keep the following disjoint degree rectangles.

* Low uses a≤12, e≤12. Split s below 4 and from 4 up.
* High uses e>12 with arbitrary a, or e≤12 with a>12.

Use the actual raised menu entries of AnyPrice in each rectangle.
For each front lookup key I and rear lookup key J put

    A_I(X,Y) = Σ A_I(a,h) X^a Y^h
    B_J(S,X,Y) = Σ B_J(s,s+t,i) S^s X^t Y^i.

Keep a≤n, t≤n, s≤k. Use separate I lanes for both countKey
choices when needed, selecting the right one by s+p in §2.
A live count reduction at s+p≤12 implies the region is low.
J includes rearKey with its isolated-mask bucket. The two s
ranges in the low case ensure a constant key convention.

The unscaled fee at s,p,y is the corresponding coefficient of

    F_IJ = Σ_r (∂Y^r A_I / r!) (∂X^r B_J).

Indeed its monomial has p=a+t−r and y=h+i−r, with multiplier
choose(h,r) t↓r. These are precisely the guards and multiplier
of oneFee. All divided derivatives are integral. Terms with p>n
are discarded. A term with a>n or t>n cannot reach p≤n since
r≤min(a,t).

**No derivative loop is needed.** Put L₀=A and update

    L_(t+1)(d,h) = L_t(d,h) + (h+1) L_t(d+1,h+1).

This is (1+X^−1 ∂Y)^t A at step t by induction. No negative
exponent survives since h≤a. Its r-th term has multiplier
choose(t,r) h↓r, equal to the one above. Multiply L_t by
X^t times the t slice of B and add over t. At step t retain only
d≤n−t. The update of the next retained triangle reads only the
current retained triangle. For the low rectangle use the smaller
p ceiling P=min(n,24−sMin), since a+e≤24. Otherwise P=n.
When a rectangle starts later, advance L through the initial t
values before the first multiplication.

Let I,J also denote the two lane counts, and let i,j be their
zero-based indices. Pack an output at index

    y + (q+1) [ i + I (p + (P+1) (j + J (s−sMin))) ].

Pack L_t using h,i,d,0,0 for the five digit fields (the last
field here means offset zero). Pack B_t using its flagged count,
0,t,j,s−sMin. Addition of indices agrees with multiplication of
monomials, since d+t≤P and h+rearFlag≤d+s+t≤q. All mask pairs
and all s are obtained in one integer product per t. A radix
strictly above Σ_t L_t(1) B_t(1), summing all included lanes in
each factor, suffices for no carries. A sharper per-lane bound
can use the maximum over lane pairs of that same product sum.
For a reduced p ceiling, trim the input triangle before packing.

## 2. Supply the dual price polynomial

Write C_r(x)=(1+4x)^min(r,3)(1+2x)^(r−min(r,3)).
Let U_b=payout(n,2,b). For a given c use the pooled rightBill R
and summed Panel.bill T of Warm fold §2. For each m,v,j,b let
D be leftBill on discarded and W be carriedRead on income. For
each front/rear key pair sum the following polynomials, tagging
the owner-zero count choice separately until extraction.

    (1+z)^(k−j) U_b [
        D R C_(n−b)(x) + [k+b>cap] W T C_n(x) ].

Here 0≤j≤k and 0≤b≤min(n,25). Assign the rear bucket using j+b.
For fixed m resolve the front count choice by masking the output
at s+p≤12 or above it. The coefficient at z^s x^p times s! p!
is exactly the hot price before its thermal and 2048 factors.
The degree of C_(n−b) enforces the debt guard without restricting
the late term. The s factorial gives (k−j)↓s. One can accumulate
the j sum by Horner evaluation at 1+z and generate C recursively
by its linear factors. For mask weights which share a key, sum
their prices before multiplying by the fee.

For N=s+p and u=max(0,q−c−N), the remaining multiplier is

    2048^(q−N+q−u) [Y^(28−y)] initialWord_c(Y) (2048+8Y)^u.

Use initialWord in reversed order as in Thermogram. Sum over
c=0…6. The seven powers update by a linear factor as N decreases.
For clipped indices use the actual hotRead extraction convention
and its proved digit bounds. The nonzero billing support should
be established before using a restricted thermal identity.

Below the cap keep the two readBand weights in costRead. Add
their products with anchor and rise at each (q,N,j+b,k−j−s,y,c)
times (k−j)↓s p! 2048^(q−N) only when k+b+p≤q.
Use the thermal keys in Warm fold §4. Division, positive part
and maximum are taken before adding. The price polynomial above
already includes debt in this region. There is no late term here.

This yields a dual vector G in the same order as F. For each
rectangle of length M take digit M−1 of F times reversed G.
Choose a common radix larger than M max(F) max(G) and both
maxima, repacking F if necessary. Splitting into consecutive
chunks and summing their own middle digits gives the identical
dot by partition of the index set. The four rectangle scalars
sum to the (q,k) contribution. Keep owner channels separate if
the consumer requires four sums, by partitioning the price
weights before the dot. The single-sum estimate assumes one
final comparison after adding the four owner contributions.

## 3. Kernel schedule and open costs

Run `python3 -I -B docs/reduction/scripts/warm_series_2752.py`.
The [check](scripts/warm_series_2752.py) compares direct expansion,
derivative pairing, packed recurrence with multiple lanes and
the dual hot coefficient formula on synthetic data for q=2…9.
It separately counts the structural schedule at q=12…28.

There are 13 low front keys after merging 11 and 13 into 7, plus
at most six owner-zero alternatives. High has four cardinalities.
Rear has at most 30 keys, or ten with pooling (five ordinary
cardinalities and five isolated keys). Using these bounds gives
1126 rectangles, 9656 fee multiplications and 290953850 output
digits in rectangular storage. Counting with actual key domains
but keeping scalar y-polynomial products instead would use
47303381 products, still about 687 serial hours by the first probe.
The new schedule visits 3141986910 rectangular digit slots in
the t products. Its largest rectangle has 1653000 digits.

**Sensitivity calculation.** The following are local GMP CPU
measurements, outside Lean, for one mpz_mul on random operands.
A 1 MiB by 4 MiB product took 0.078751 s and a 4 MiB square-size
product of distinct operands took 0.199783 s. Against these
rates, charging 384 or 512 bytes per fee digit and 2048 bytes
per final dot digit gives respectively 6.29 or 8.39 CPU hours
for the fee products and 7.88 for the dots. With 357 modules
and 15.03 seconds per module of extra overhead the illustrative
four-lane elapsed times are 3.92 and 4.44 hours. These assume
linear scaling by the larger operand's bytes, four independent
cores and no extra costs. The radix widths are hypotheses.
The module overhead uses the entire second probe as a proxy.
There is no measured kernel time yet for the new recurrence.

Do not materialize the largest full dot. At 2048 bytes per
digit one operand would exceed 3 GiB. Split by consecutive
rear and s lanes and use short dot chunks. Retain only the
current triangle, slice and accumulator. The next benchmark
should charge input construction, radix proofs, repacking,
price assembly and repeated reduction. Any lane splitting
must account for repeated front work and the actual operand
sizes. At 357 checks, four lanes and ten hours, the absolute
ceiling is 403 seconds per check on average before other roots.

Still tabulated or generated are raised menu suprema, the two
cohort bills, cube quotes, schedules, the seven initial words
and the nonlinear envelope keys. The 32 MiB gate rules out
shipping expanded vectors. Generate the inputs from checked
sources and retain only scalar checkpoints. No size, memory or
time pass follows until the omitted work is measured.
