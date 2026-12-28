# From the ledger loops to the selected warm row

The reference is main at c1e19cca. The AnySmall, AnyShare,
AnyPrice, AnyGenerated, LoopPay, LoopCash and Panel sources
with prefix Uniform2754ChainWarmProofTraceLagHorner agree
with 1ecf9bd5. The following is a paper identification.
The Lean consumer on bramcohen/w9-warm-masks in WarmConsumer2752.lean starts after the
identification, at the guarded fee sum with the stored pooled
rear digits, quote words and hot inputs. All pilot file names
below refer to that branch. The [production route](WarmScale2752.md)
uses main’s cube directly and shares the price calculation.

## Exact boundary

Take AnySmall.row with q=28, cap=9, income W, discarded X,
arbitrary schedules, shared 28, m=1 and k=13. Sum over v
from 0 to 15 and **keep only s=4**. In particular, the desired
left side in ledger notation is

    Σ_v Σ_{p=0}^15 Σ_{y=0}^{4+p} Σ_{j=0}^9 Σ_{b=0}^15
      part 28 9 W X Z₁ Z₂ (shared 28) 1 v 13 j b 4 p y.

To apply WarmConsumer2752.warm_row_bound, bound this display
by warmRow L D with

    L(j) = leftBill 28 W 1 13 j
    D(j) = leftBill 28 X 1 13 j.

The right side is WarmAll2752.bookedTicks L D. The result is
in integer ticks. The other thirteen s values even at this k,
other first masks and counts, the other loads and the final
conversion to the [warm charge](WarmCharge2752.md) are outside
this comparison.

## Reindexing

Remove the fee-zero test in part by zero multiplication.
In LoopPay.entireRead, 13>9 and 13+b>9 remove both schedules.
Write U=payout(15,2,b), V(n,p)=payout(n,3,p), H(c)=hotRead(28,4,p,y,c)
and A(h,i) for amount at offset v(j+b+1)+i in Cube16B8.data
at (j+b,b,h). Extract the common factor (13−j)↓4 times U.
For each i from 0 through j+b the remaining two terms are

    L(j) V(15,p) H(min(6,i)) Σ_{h=0}^b A(h,i)
    [p≤15−b] D(j) V(15−b,p) H(min(6,i)) max_{h=0}^b A(h,i).

Indeed, Panel.bill uses one column below six and the sum of
all remaining columns at six. Interchanging the h and i sums
gives the first term. LoopCash.rightBill already takes the
maximum separately at each i. Taking the maximum after adding
columns would change the second term. There is no p guard on
the first term.

Multiply by the fee. Its class depends on v and j+b, so keep
these fixed while summing y then p. Fold p! times 2048^(24−p)
into the fee. Its product with H gives the inner sum of
the contraction in WarmWeights2752.lean. Use n=15 or n=15−b
respectively. Bring j outside, followed by b, v and i. This
is precisely the payment order of WarmAll2752.lean.
All rearrangements are distributivity over finite natural sums.

## Remaining Lean identifications

* Relate the first menu and pooled rear digits to AnyShare.shared.
  Use the first-key calculation in WarmLedger2752.md and the
  eligible sets and attaining witnesses in WarmPool2752.md.
  With a≤p the two expressions p−a+4+r and 4+p−a+r agree.
  Relate the factorial ratios to choose and descFactorial.
  The consumer proves the guarded-to-triangular fee exchange.
* Prove that the amount from Cube16B8.data is bounded by the
  corresponding quote in WarmMasks2752.md, or instantiate the
  ledger with that same cube. WarmCore.last certifies coverage
  of a target. Coverage by two words alone gives no ordering
  between their amounts.
* Identify the payout and hot readers, including the starting
  moment numerators in WarmDualInput2752.md. Here c+4+p≤25,
  so the truncated exponent 28−(28−(c+4+p)) equals c+4+p.
  Then formalize the finite-sum argument above. Upper bounds
  on nonnegative inputs suffice by monotonicity of sums,
  maxima and products.
