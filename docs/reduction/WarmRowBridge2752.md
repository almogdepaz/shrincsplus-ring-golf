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

## Brief 1. Last book and hot moments

Use the namespace and open declarations of LoopCash, with
`open Finset`. The module names below have the prefix at the
top of this page. Import LoopCash, which already uses Panel,
ThermalAccess, ThermogramPilot and PoolFunding. The production
reader uses Uniform2754ChainWarmProofTraceCube16B8 directly.
The two inputs below are main's actual cube and PackedRates.code.
No additional histogram or private numerator premise is needed.

```lean
def amt (j b v h i : ℕ) : ℕ :=
  WarmCore.amount (WarmCore.Cube16B8.data (j+b) b h) (v*(j+b+1)+i)

def signalAt (q N y c : ℕ) : ℕ :=
  extract ((2048 + (8 <<< 4096))^(q-(c+N)) * code c) y *
    2048^(min q (c+N))

theorem hotSignal (q s p y c : ℕ) :
    hotRead q s p y c = signalAt q (s+p) y c

theorem panelColumn (j b v h c : ℕ) (hc : c < 7) :
    Lag.Horner.Panel.bill WarmCore.Cube16B8.data j b h v c =
      ∑ i ∈ range (j+b+1), if min 6 i = c then amt j b v h i else 0

theorem debtColumn (j b i v : ℕ) :
    rightBill j b i v = (range (b+1)).sup (fun h => amt j b v h i)
```

In hotSignal unfold hotRead, hotVector and PackedRates.combine.
The exponent is truncated even for c+s+p>q. Use
`PackedRates.ready c hc` for c<7 and LoopCash.hotReadEq to
connect to the original rounded moments. For panelColumn use
the single matching index when c<6, including the empty case
c>j+b. At c=6 convert Token.accumulate to a range sum.
Use Fallback.peakEq for debtColumn. Keep the maximum inside
the i sum. For the two left multipliers retain LoopCash.leftBill
with Cube16B7.data and use leftDebt and leftFlat. Keep payout
itself or use PoolFunding.payoutEq. The schedule proof consumes
warmReadEq separately.

[The quote check](scripts/warm_quotes_2752.py) in compute
compares both subset summations for all 1360 pilot words.
[The reader check](scripts/warm_read_2752.py) in check compares
the packed hot signal and both contractions for the full mask.
[The fold check](scripts/warm_fold_2752.py) in check_rows tests
the pooling and all four guards with synthetic columns.
Only the main cube defines amt. The quote generator's file
comparison requires the pilot checkout, so invoke compute
alone on main. The three Lean statements above must be generic.

## Brief 2. One combined bound into loadVia

Import AnyShare and use the namespace and opens of AnySmall
inside AnyLoad, with `open Finset`. The target accepts a single
upper bound U on the sum over owners. Shared terms can then
be charged once. The arithmetic calculation supplies rows and
the schedule calculation supplies the two ValidTables proofs
and guards. No four-way split of U is required.

```lean
theorem loadShared {i : Fin 28} (T : Frames i) (B : WidthBasis i)
    (cap : ℕ) (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 12 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (guards : ∀ d, certified (i.val+1) cap d (Z₁ d) (Z₂ d))
    (U : ℕ) (x : ℚ)
    (rows : (∑ d : Fin 4, total (i.val+1) cap (income T B) (discarded T B)
      (Z₁ d) (Z₂ d) (Large.Generated.shared (i.val+1)) d) ≤ U)
    (bill : entryRate B * (U : ℚ) ≤ x) :
    Tight.Witness (2^500) i x
```

Apply AnyLoad.loadVia with constant fee function across owners
and `Large.Generated.sharedOk` using i.isLt. Set values d to
the exact summand of rows so upper is reflexive. For bill use
Nat.cast_le, mul_le_mul_of_nonneg_left and transitivity. Follow
InvoiceNat's proof of nonnegativity after unfolding entryRate,
using B.nn, both factorOk facts and denominatorAtPos. Retain
the exact rational division order.

For q=i.val+1 use cap 7 through 16, 8 through 23 and 9 through
28. The load-28 endpoint is x=35944194442/10^9. Use
[the input index](scripts/warm_inputs_2752.py) in inputs for
the width, table and band obligations, and
[the cash check](scripts/warm_charge_2752.py) in cash and main
for the shared fee selection and posted load ceilings.
They check the historical AnyQ files, not an installed family
of high-load certificates. Main provides the generic loadVia,
InvoiceNat and AnyShare interfaces. Keep the theorem independent
of generated WideBatch and AnyQ load modules. Instantiating
the tables, proving the shared bound and comparing each bill
are separate obligations.
