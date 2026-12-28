# Finishing the eight high-load dates at 2,752 bytes

The fourth premise of [large_note](../../src/Uniform2752LargeCut.lean) is

```lean
hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
  2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
  else 0) ≤ 114961936
```

This is a paper proof with two exact checks. It uses the joint inequality
of [DeepJointCensus](DeepJointCensus.md). All weights are for the
individual loads in [Large §1](Uniform2754WorkerThreeLarge.md).

## 1. Physical inequality before rounding

Fix width index k, load n=i+1 in 29…45 and first date j in 36…43.
Let L be Load.unitCap k, w = 2^20 · 10^6 · npos k · Load.common k n
and W = w L. The summand at j equals w times
[occurrenceCost](../../src/Alias29ContactsPartition.lean) by pulling
L through the bucket average. By [partition](../../src/Uniform2754ChainRepairPhysicalClasses.lean)
this is w times the sum of the nine complete pieces, since j ≥ 34.
No cap event A is imposed. Write s=40 if j<40 and s=44 otherwise.

Use the histories of [Guard §1](Uniform2754WorkerThreeGuard.md).
For a target and a region E write p for its probability and v for
its representative population. Every term below is first multiplied
by W p, summed over E and averaged over the target. The two cases
are different.

* At s=40 apply outerDraw, regionBound and the nonnegative reindexing
  and folded identity of [Cohort40](../../src/Uniform2754ChainOrderedProofCohort40.lean)
  as in Guard (1). Each of sizes d=3,…,10 is ordered. The upper
  charge is the inventory basket at that size. The remaining piece
  receives the separate charge in §4 below.
* At s=44 apply [closeOuter and guardAt](../../src/Uniform2754ChainOrderedProofLastFour.lean)
  and [bySize](../../src/Uniform2754ChainOrderedProofCohort44.lean)
  as in Guard (2). The upper charge for the **sum** of the nine
  pieces is the sum of the baskets for d=3,…,n. In particular
  rounding the outputs separately gives no componentwise comparison
  of physical classes.

In both cases stop at the region inequality before applying any
small-load or group estimate. The coefficient outside the history
average is W because occurrenceCost already contains L.

## 2. The two nonselected prices

Write π=(a,h,z) for the profile and c for the center count. Set
Q=2048, D=2^(s−1−j), J=Q/D, δ=1 if s=44 and 0 otherwise. Use

    e_d = [X^d] (1+8X)^h (1+4X)^z (1+2X)^(a−h−z) (1+X)^(n−a),
    U = (Q+δ + Y + Z)^(n−a) (Q+4δ + 4Y + 16Z)^(a−c)
        (Q−(1−δ)J + JY)^c.

For the selected degree d the inventory is bounded coefficientwise
in Y,Z by R(v) e_d U / Q^(n+d), with R the product of reserve fees.
Indeed the four choices in [Fold](../../src/Uniform2754ChainOrderedProofFold.lean)
are selected, away, join and away times fresh. Factor out the reserve
of each lane. By the profile comparison in [Guard §3](Uniform2754WorkerThreeGuard.md)
the selected rates, up to permutation, are bounded by the rates of
e_d divided by Q. For the other three choices discard the reserve
denominator since each fee is at least one.

For clarity, a ready released lane must have lag at least nine at
the stop, since its offset is at most four and 5·2^8 < 2049. This
gives a join numerator at most four. Old releases have lag at least
eleven and unused lanes have the same unit bound. The guard units
are at most sixteen on recent lanes and one on old ones. These
also bound the ordinary fresh numerator, since the released base
is at most eight and at most one on old lanes. At s=44 away has
the additional join allowance on noncenters, which cancels against
the denominator of fresh in their product. The c centers have
join probability 1/D and no fresh term. These give the three
factors of U by the lane calculation in Guard §3.

For each selection with nonzero coefficient only noncenters
were selected. Reinsert their factors from U/Q^n, using that
each has constant at least one after division by Q. This leaves
the original center factors intact even when J=Q and s=40.
Summing over all degree-d selections proves the bound without a
product assumption on the selected identities and later joins.

Let V be the integer terminal table of §3 with denominator B.
Define P_r for r=0,1 by

    P_r(n,a,c) = Σ_(i,b) [Y^i Z^b] U · V(i+r,b).

All indices satisfy i+r+b ≤ n+1 ≤ 46. For a direct recursion
start at (r,0). At each factor A+C Y+F Z branch with weights
A,C,F to the same index, the next first index or the next second
index. The value after all factors is V at the final index.
Distribution over the product proves the formula, including pure
shifts. This recursion checks the two prices independently of the
binomial center contraction in Guard.

## 3. Terminal and path tables

Use I(u,v)=1020^5 · [merged](../../src/Alias29PinAllInvoice.lean)(u,v)
for u+v≤4, zero elsewhere. At s=44 use V=I and B=1020^5 directly
by countPay. At s=40 use B=1020^5 · 2025 · 32400^8. For this stop
the following is the integer form of [Guard §4](Uniform2754WorkerThreeGuard.md).
Put

    P(l,i,r) = Σ_(u+v≤4, v≤r) C(i,u) C(r,v) I(u,v)
                 (r−v)! [X^(r−v)] ρ(X)^l.

Here ρ starts with coefficients 0,1,1,3,8,27,84. At m≥7 use
⌊4^m · 280000/1048576⌋. Use ordinary convolution to degree 46,
which retains every coefficient needed. This P is nonnegative and
increasing weakly in i, by the same properties of binomial counts.

For k initial lanes and t additional lanes with k+t≤8 form

    R_kt(i,l) = 32400^(8−k−t) Σ_(target,M)
      [X^i Y^l] (a+bX)^k (c+dX)^t (Y−1)^|M|.

Here (a,b,c,d) are the four block numerators for that target word
and test mask M in [block4](../../src/Alias29PinAllNumbers4.lean).
The two binomials count final centers. The last factor implements
iteration of shift minus identity on the number of remaining tests.
By [Rows](../../src/Uniform2754ChainScalarProofRows.lean) the signed
sum is a nonnegative direct row with the stated scaling. At X=Y=1
only the empty mask contributes, giving total 2025 · 32400^8 · 6^t
since a+b=32400 and c+d=6·32400 for every empty mask. The unscaled
mass identity 6^t also holds for larger k+t.

By expanding the word step on the t chosen lanes and applying
the terminal polynomial of [Scalar Guard](../../src/Uniform2754ChainScalarProofGuard.lean)
as in Guard §4, an upper numerator V(k,b) is

    Σ_(0≤t≤b) C(b,t) ·
      { Σ_(i,l) R_kt(i,l) P(l,i,b−t)                  if k+t≤8
      { 2025 · 32400^8 · 6^t max_(l≤4) P(l,k+t,b−t)  otherwise.

Indeed each possible i is at most k+t. Use monotonicity in i
and the full row mass for the second line. Thus no truncation
of the possible numbers of joining lanes has been assumed.

For the template counts put H=45−j and let N(d,g) count complete
paths of length d and last generation g using the full H levels.
At a right endpoint r start with any interval containing r whose
left endpoint exceeds the preceding right endpoint (initially −1).
The next right endpoint increases strictly. Stop at 2^H. The
centered half-open intervals with half-width 2^(H−1−g), clipped
to the domain, partition the sites for each g. Thus generating
all these intervals and counting suffixes from (−1,0) computes
N by induction on the remaining distance. Enlarging the template
generation cap preserves every actual path and its last generation.
Set b(H,d)=Σ_g N(d,g). At s=44 the maximum lengths for j=40…43
are 17,9,5,3 respectively. Only lengths through 45 could be used.

For a degree d define two integer multipliers A_d,C_d by summing
the following pairs against d! N(d,g) over g.

| Stop | First | Second |
|---|---:|---:|
| 40, j=39 | 0 | 2^g |
| 40, j<39 | D−1[g=0] | 2^g |
| 44 | D f | f 2^g |

Here f=1 for d<11 and 2 otherwise. Division by D gives respectively
the off and carried contributions of [Carrier40](../../src/Uniform2754ChainOrderedProofCarrier40.lean)
and [Saturation](../../src/Uniform2754ChainOrderedProofSaturation.lean)
in Guard (5). The carried contribution uses V(i+1,b), explaining
the shift r=1. All multipliers are nonnegative, so the upper
tables and enlarged paths suffice.

## 4. Incorporating the joint weights

Let Y[c,π] be the retained integer census and E₀ the prefix loss
at the same cutoff. [DeepJointCensus](DeepJointCensus.md) bounds
the history masses including R(v) by this census at scale 2^256
plus missing numerators of total at most 2E₀. For the missing
part use the single profile π*=(n,3,1), replacing P_r separately
by max over c of P_r(n,n,c). Indeed the sorted rates of π* dominate
all admissible sorted rates, and at fixed c replacing an old
factor by a recent one increases U coefficientwise. Nothing here
uses monotonicity in c.

Thus sum over retained states of weight y=Y[c,π] and one extra
state of weight 2E₀ with these replacements. The contribution
for degree d is bounded in ticks by

    W Σ y e_d (A_d P_0 + C_d P_1) / (2^256 D Q^(n+d) B).

This follows by substituting §§2–3 in §1 before averaging. Use
d=3…10 at stop 40 and 3…n at stop 44. Sum these numbers by
label min(d,11), taking one ceiling per label, width, load and date.
At stop 44 this is a decomposition of the upper sum only.

At stop 40 also use the following single ceiling for label 11.

    W min(1,2n/2^H) Σ_(d=11)^n 2 b(H,d) d! Σ y e_d / (2^256 Q^d).

To see this, forget c by summing the joint masses. The product
of reserve fees still occurs just once. For H=6…9 retention is
the identity and degree is d. The population inequality for a
fixed template then charges twice the product of the d distinct
owner rates, the size factor from degree eleven on. Sum over
injections to obtain d! e_d/Q^d after the reserve comparison.
There are at most b(H,d) templates. The exterior leaf estimate
applies to their prior and observed conditions before averaging,
giving min(1,2n/2^H), as in [Deep §5 (5)](Uniform2754WorkerThreeDeep.md).
The same profile domination pays the lost terms for this expression
as well. Applying an upper census to two nonnegative charges incurs
both error charges, as required.

## 5. Checks and scope

Run from the repository root with Python 3.11+, a C++17 compiler
with 128-bit integers and Boost.Multiprecision headers.

```sh
python3 -I -B docs/reduction/scripts/deep_final_tables.py
python3 -I -B docs/reduction/scripts/deep_final.py
```

The [tables check](scripts/deep_final_tables.py) starts with the
shared 1,943 block types and 15 invoice entries. It expands binomial
coefficients by mask size and takes signed differences after
summing targets. All 45 exact rows have the required sign and
mass. All 1,128 entries at k+b≤46 agree with the stop-40 table.
The suffix check agrees at heights 2 through 9 through degree
45, retaining the final generation.

The [finish check](scripts/deep_final.py) takes the original
physical weights, cutoff, prefix generator and loss calculation
of [Prefix fold §5](Uniform2754WorkerThreePrefixFold.md), using
the same terminal and path tables tested above. It branches by
lane for P_r and uses binomial convolution for e_d. It contracts
the moments by degree **before** applying the path multipliers.
It does not call Guard's price_row, selection or centered, or
the original moment or complete-cell calculators. The joint
transcript and the 3,672 integer outputs are checked against
the two digests of [Large §5](Uniform2754WorkerThreeLarge.md).

| Date | Guard outputs | Separate label 11 |
|---:|---:|---:|
| 36 | 39,501,534 | 52 |
| 37 | 20,972,542 | 51 |
| 38 | 11,118,289 | 51 |
| 39 | 8,579,348 | 51 |
| 40 | 16,184,995 | 0 |
| 41 | 8,411,261 | 0 |
| 42 | 5,758,921 | 0 |
| 43 | 4,434,841 | 0 |
| Sum | 114,961,731 | 205 |

There are 816 zero outputs, as expected from the length limits
at j=41,42,43. The two sums give 114,961,936 ticks. The result
uses the prefix loss estimate and the physical interpretations
of the tables on paper. Neither checker proves those claims in Lean.
