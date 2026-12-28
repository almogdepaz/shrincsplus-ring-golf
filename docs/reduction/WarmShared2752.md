# Sharing the dual prices across loads at 2,752

This supplements [Warm series](WarmSeries2752.md). Use n=q−k.
Precompute on n+j≤28. Then group the 357 scalar checks into
29 modules by k, each checking max(12,k)≤q≤28. The shared rows
can be proved once and streamed by j. This reduces duplicated
work and imports. It does not identify different q-dependent
menu entries.

## 1. Debt and late at once for every n

Fix j,v,c and a live bucket. For isolated masks use the bucket
of j+b from [Warm fold](WarmFold2752.md). It is independent
of q here because q≥12. Set R_b and T_b to the pooled rightBill
and summed Panel.bill, zero outside the bucket and for b>25.
Use the original v until assigning rear keys. Neither array
depends on k,q,m or the schedule. Define

    C_l(x) = (1+4x)^min(3,l) (1+2x)^max(0,l−3)
    U_n(b) = [y^b] (1+4y)^min(2,n) (1+2y)^max(0,n−2)
    D_n(x) = Σ_b U_n(b) R_b C_(n−b)(x).

Take b≤n throughout. For n≥2 write r=n−2. With all series
truncated after degree 26, form the three products for i=0,1,2

    A_i(z) = Σ_u 2^u R_(u+i) z^u/u!
    B_i(z,x) = Σ_w C_(w+2−i)(x) z^w/w!
    D_n(x) = r! [z^r] Σ_i choose(2,i) 4^i A_i(z) B_i(z,x).

Indeed b=u+i and n−b=r−u+2−i. The factorial ratio gives
choose(n−2,u). Summing i recovers U. The B factors are common
even across j,v,c. To remain integral multiply each series by
28!, then divide the extracted product times r! by (28!)².
Every surviving monomial has integral final coefficient.
Use D₀=R₀ and D₁=R₀ C₁+4R₁. The C rows past degree three
are successive multiplications by 1+2x.

For late, replace R by T and C by 1 in this transform. This
gives L_n = Σ_b U_n(b) T_b. The late polynomial is

    C_n(x) [ L_n − Σ_{0≤b≤min(n,cap−k)} U_n(b) T_b ].

An empty correction is zero when k>cap. The subtraction
removes an actual subsum and must precede any upward rounding.
Apply the two left bills only after retrieving D and the late
polynomial. Then do the j Horner step and lane grouping of
Warm series §2. The three-product identity is an option for
batched generation. Direct triangular construction of the
shared rows may be cheaper at small n.

## 2. Thermal words and the nonlinear envelope

For r=q−s−p and u=max(0,r−c), remove the factor 2048^q from
the combined hot and fee scale. The remaining multiplier is

    2048^min(r,c) [Y^(28−y)] initialWord_c(Y) (2048+8Y)^u.

Thus all loads use one triangular array r+y≤28 for each c.
Restore the common factor for the hot contribution only.

For the envelope keep h=j+b, x=k−j−s and put U=r−h.
The signal before scaling at l is digit y of

    combine (U−a) a (h−c) (code c),    a=x+l,  x≤a≤U,

with truncated h−c. This shares even the signal calculations for
different starting x. Denote these nonnegative digits by v_a.
Beyond U the signal vanishes. With W=2048^(min(c,h)+s+p)
the initial value is W v_x. Store the largest positive ratio

    (v_a−v_x)/(2^(a−x)−1),    x<a≤U,

as a numerator d and denominator e using cross multiplication.
If no increase occurs use (0,1). Then rise is zero for d=0
and floor(Wd/e)+1 otherwise. Anchor is max(W v_x,rise).
For positive differences the map t ↦ floor(Wt)+1 is monotone,
so a maximizer before rounding also attains the rounded maximum.
This handles strict rounding at an integer and zero separately.
Multiplying a previously rounded rise by W would be wrong.

Every lower-load key (r,h,x,y) occurs already at q=28.
Indeed y≤q−r≤28−r and h+x≤min(cap(q),r)≤min(9,r).
At 28 take s=j=0, b=h, k=x and p=28−r. This realizes the same
unscaled signal inputs, with the new scale applied only at use.

## 3. Counts and timing

Run `python3 -I -B docs/reduction/scripts/warm_shared_2752.py`.
The [checker](scripts/warm_shared_2752.py) compares every allowed
q,k,j using random 520-bit rows, including the cutoff, cap
changes and n=0,1. It checks the slope identity on synthetic
signals at all keys, including no-increase and integer slopes.

| Work | Separate | Shared |
|---|---:|---:|
| Debt vectors per lane | 4131 | 435 |
| Debt p entries per lane | 34595 | 4495 |
| Debt b,p terms per lane by direct construction | 232947 | 35945 |
| Hot positions per c | 4131 | 435 |
| Envelope slope keys per c | 118220 | 15345 |
| Signal positions per c | 826919 | at most 28645 |

There are 2855 late correction terms per lane across all q,k,j.
The signal bound uses all possible values of truncated h−c at
once before attaching c. The numbers exclude the final assembly
of G and do not reduce the number of distinct raised menus.

The isolated WarmPackedPilot2752 build at d80f8f083b took 7.74 s
elapsed, 0.59 s user, 1.29 s system and 899170304 bytes max RSS.
Both modules passed with zero private imports. The product had
no axioms and middle used propext. It included one 4 MiB result
and one 512-entry widened dot. At 29 modules a 7.15 second
elapsed overhead per module costs 0.058 hours before parallelism.
The older probe's 0.59 user seconds includes widening and checking
the full replicated product. The narrower common-radix schedule
needs its own marginal timing. For a four thread-hour allocation
the available user work per (q,k) after that overhead averages
39.75 seconds, including menus, assembly and envelope.
