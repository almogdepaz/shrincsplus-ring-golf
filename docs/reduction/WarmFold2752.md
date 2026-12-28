# Computing the repaired warm rows at cut 26

This is an exact evaluation plan for [WarmCharge2752](WarmCharge2752.md)
on loads 12–28. It changes neither the ticket rounding nor the
envelope. Use the TraceLagHorner modules of 1ecf9bd5. Leave 3–11
on their own price proofs. The proposed kernel replay has not been
timed. The work counts below explain why a literal transcription is
unlikely to suffice.

## 1. Compute all fee coefficients together

Fix q,m,k,s,p in AnySmall.row. Set N = s+p. AnyShare.shared fixes
the representative mask, the count key and the factor
C = p! 2048^(q−N). For v other than 4 and 8, n = 0. For v = 4 or
8, live = j+b ranges from 0 to k−s+min(25,q−k) without gaps. Hence
n is live through 5, 10 for live 6–10 and 11 afterwards by capAt
and blockLimit. In particular there are at most 30 pairs (v,n).
Use the exact firstKey and rearKey lookups of AnyGenerated.

For each high flag H let A(H,a,h) and B(H,e,i) denote the early
and late entries **after** raiseTicket in AnyPrice.oneFee, with
the preceding keys. For d from 0 through p, put e=N−d. Form

    L(d,H,t) = Σᵣ A(H,d+r,t+r) choose(t+r,r) (p−d)↓r,   0 ≤ t ≤ d,

where ↓ is the falling factorial, 0 ≤ r ≤ p−d and the summation
requires H = (d+r > 12 or e > 12). Empty sums vanish. Then the
fee vector indexed by y is the coefficient vector of

    C Σ_{d,H} (Σ_t L(d,H,t) X^t) (Σ_{i=0}^e B(H,e,i) X^i).

To prove this, use d=a−r, t=h−r and i=y−t in the nonzero branch
of oneFee. Its guards give 0 ≤ r ≤ h ≤ a ≤ p and 0 ≤ i ≤ e.
Conversely take a=d+r, h=t+r, y=t+i. Now y ≤ d+e=N and all the
guards hold. This bijection preserves e=p−a+s+r and both factors.
Region.high tests whether either degree exceeds 12. Thus the
coefficient formula includes every summand exactly once. L is
independent of v,n, so compute it once across the entire second
mask loop. For fixed d the second flag is needed only if
d ≤ 12 < p and e ≤ 12.

Use multiplication in the naturals. For each (v,n) choose a power
of two R strictly larger than

    Σ_{d,H} min(d+1,e+1) max_t L(d,H,t) max_i B(H,e,i).

Every unscaled coefficient is bounded by this number. Evaluating
at X=R and extracting digit y therefore recovers exactly the desired
sum before multiplication by C. Use R ≥ 2 even for zero tables.
A reusable proof is to expand the finite product, group terms of
equal exponent and induct on digit position by division and remainder.
This uses only nonnegative integers. Do not distribute raiseTicket
through any of these sums.

## 2. Move the y sum outside the expensive loops

For fixed q,m,k,s,p,v,n write f for the resulting fee vector and
precompute seven numbers

    H_c = Σ_y f_y hotRead(q,s,p,y,c),   0 ≤ c ≤ 6.

These are also middle digits of packed products with the second
vector reversed. The bound (N+1) max(f) max(hotRead) suffices for
every digit. Now traverse j,b only once for each v. Select H by n
as above. Write D=(k−j)↓s, U=payout(q−k,2,b), and g for k+b+p ≤ q.

* If g, add D U leftBill(q,discarded,m,k,j) payout(q−k−b,3,p)
  times the sum of H_c times the pooled rightBill. Pool over all
  i in 0,…,j+b with min(6,i)=c, including all i ≥ 6 in the last bin.
  This is the debt term of LoopPay.entireRead by LoopCash.debtRead.
* If k+b exceeds the cap, add D U carriedRead(q,cap,income,Z₁,m,k,j)
  payout(q−k,3,p) times the sum over c of H_c times the sum over
  h=0,…,b of Panel.bill(Cube16B8.data,j,b,h,v,c). This is lateRead
  in loadedRead. **This term has no g guard.** In particular it can
  coexist with debt or survive by itself.
* Otherwise if g, add D times the dot product of f with the vector
  whose y entry is the sum of costRead over c=0,…,6. Otherwise
  loadedRead vanishes. Evaluate riseAt, rise and anchor for each y
  before contracting. Neither floor division nor maximum commutes
  with the contraction.

Each step follows by distributivity. Even when f_y=0 it reproduces
the zero shortcut in part. Precompute the two sets of seven coefficients
for rightBill and Panel.bill by (j,b,v). The hot vectors are independent
of m,k,v,n. The anchor and rise vectors are independent of m,v and the
two schedules, so one can share their certified definitions without
changing any rate or inequality.

## 3. Kernel plan and resource tests

Prove the two identities generically against AnySmall.row. Use the
existing authorized and certified obligations and the same rational
comparison in loadVia. Compute the front array once per (q,m,k,s,p)
and reuse it in a bounded fold. Reduce each partial sum before advancing
to the next slice. Begin with one (q,m,k) equality and keep the split
at s available if the equality exceeds the worker memory cap. Combine
slice equalities by the finite sum identity. Benchmark q=28,k=13
for the largest rectangular loop, k=0 for degree 28, and k=9 for
the envelope boundary. Include both owner zero and a nonzero owner.
Record peak RSS, total elapsed time and serialized size separately.
A repeated expression in a definition alone does not prove that the
kernel will share its evaluation.

[The count and identity check](scripts/warm_fold_2752.py) runs with

    python3 -I -B docs/reduction/scripts/warm_fold_2752.py

It compares exact synthetic vectors on all 435 pairs s+p ≤ 28,
including both fee regions, and tests all four combinations of g and
the cap guard. For q=12,…,28 it enumerates loop lengths. The first
two counts assume full unfolding without sharing. They are structural
counts, not timing or allocation measurements.

| Work across all high loads | Count |
|---|---:|
| Original part positions | 6,486,068,160 |
| Original inner oneFee positions, including rejected guards | 5,494,998,528,240 |
| Front summands shared over v,n | 100,390,440 |
| Packed polynomial products | 114,761,670 |
| Fee digits across distinct (v,n) | 190,548,750 |
| Packed hot dot products | 107,503,410 |
| Remaining (v,j,b) visits including all outer indices | 583,561,680 |
| Below-cap y positions still requiring the envelope | 350,391,360 |

For example the original inner loop length per part is
(p+1) choose(p+2,2). Front construction takes choose(p+3,3)
summands per fixed q,m,k,s,p by summing (d+1)(p−d+1) over d.
The maximum original part count per cash equality is 5,519,360.

* **Time.** The 5,850 cash equalities at q ≥ 9 could average at most
  6.154 seconds each in a serial ten-hour budget even ignoring the rest
  of the proof (36,000/5,850 seconds). The two packed product rows
  alone need over 6,174 products/s in aggregate. The remaining visits
  need over 16,210/s. These necessary throughputs omit the envelope,
  packing, table validation and all other roots. A pilot must account
  for these too.
* **Space.** The reported roughly 9 GiB for one load-28 entry after
  the fuel change is close to the 10 GB worker limit. It gives no
  worst-case bound under 24 GiB. With d+e ≤ 28, one packed product
  before extraction needs at most 29 radix digits. For example a
  4096-bit radix digit costs at most 14,848 bytes for this result.
  This is a payload example only. Determine the radix from the proved
  bound and measure reduction memory with one slice live.
* **Size.** Even one byte per fee digit would exceed 32 MiB. Compute
  the vectors from the fold and retain only scalar checkpoints. At a
  hypothetical 4096 bits per scalar, 5,850 binary checkpoints take
  2,995,200 bytes before overhead. The 300 original Cash sources at
  1ecf9bd5 occupy 977,625 bytes in Git (sum of blob lengths), with
  the frozen proposals generated separately. Neither figure bounds the
  submitted aggregate. Check the actual artifact against the remaining
  space after other roots.

This leaves a concrete gate risk even after convolution. No measured
pass of any whole-project gate follows from the identities.

## 4. A smaller set of repeated calculations

There are two further exact savings. The first reduces the number of
thermal vectors to compute. The second removes repeated j,b loops from
the hot contribution. Neither changes the fee convolution.

### Thermal keys

In the branch k+b ≤ cap and k+b+p ≤ q write

    N = s+p,   h = j+b,   x = k−j−s,   L = q−N−h−x.

Then k+b+p = N+h+x. For 0 ≤ l ≤ L,
ThermalAccess.warmVector is exactly

    combine (L−l) (x+l) (h−c) (code c).

The subtraction h−c is truncated at zero. LoopCash.warmRead extracts
digit y and multiplies by 2048^(min(c,h)+N). Beyond L it vanishes.
The original rise ends at q−k−b = L+p, but riseAt adds only zero
after L because the signal is then at most its initial value. Hence
one can stop at L with identical rise and anchor, even at L=0 or if
the initial value vanishes. No rounding is moved across a sum.

The entire key domain is 0 ≤ N ≤ q and h+x ≤ min(cap,q−N).
Necessity follows from h+x=k+b−s. Conversely take s=j=0, k=x,
b=h and p=N. Thus for each c the 350,391,360 envelope uses in §3
take only 118,220 distinct (q,N,h,x,y) positions, or 826,919 with
l included. Similarly hotVector and its scale depend only on q,N,c,
so there are only 4,131 (q,N,y) positions per c. Generate the rows
one load at a time. The contractions against the different panels
still cost work.

### Sum the two hot coefficient arrays before using the fee

For fixed q,k,j,v,n,c sum over 0 ≤ b ≤ min(25,q−k) with the indicated
key n. Define T_j by summing U times the late Panel.bill sum of §2
only for k+b > cap. Define R_j(p) by summing U times
payout(q−k−b,3,p) times the pooled rightBill only for k+b+p ≤ q.
Both arrays are independent of m and s. With other indices fixed put

    Y_j = carriedRead(q,cap,income,Z₁,m,k,j) payout(q−k,3,p) T_j
            + leftBill(q,discarded,m,k,j) R_j(p).

The coefficient of H_c for this key and s is exactly
Σ_{j≤k−s} (k−j)↓s Y_j. Compute all s by convolution. In

    (Σ_j (k−j)! Y_j X^j) (Σ_{i=0}^k (k! / i!) X^i)

the coefficient of degree k−s is k! times that sum. Indeed
i = k−s−j, and each division is exact. Use the packing bound from
§1 with k+1 terms. To handle all seven c in one product put Y_{j,c}
at exponent 7j+c and the second factor at exponents 7i. Extract at
7(k−s)+c and divide by k!. No other channel reaches that exponent.

Across loads 12–28 this takes 507,600 late and 3,727,152 debt visits
to b, counting a visit for the vector of seven channels. The key n
is assigned directly from v and j+b. With all 30 keys allocated,
there are 1,858,950 seven-channel products for the factorial transform
over (q,m,k,p,v,n). These replace the hot part of the 583,561,680
visits of §3. Retain the separate below-cap calculation. Test both
the single-channel and seven-channel variants since the latter uses
longer integers. The script compares the coefficient identity for
all k through 28, checks every thermal key domain, and tests the
rise tail on synthetic values.
