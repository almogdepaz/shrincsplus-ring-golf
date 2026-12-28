import Uniform2754ChainWarmProofTraceLagHornerLoopCash

/-! Statement and proofs; built by the lead before landing.

New module (brief 1 of `docs/reduction/WarmRowBridge2752.md`): the book and hot-moment readers of
`LoopCash` in closed form, on main's `WarmCore.Cube16B8` and `PackedRates.code`.

* `hotSignal`: `hotRead q s p y c = signalAt q (s+p) y c`, the packed hot vector with its
  truncated exponent written as `min q (c+N)`.
* `panelColumn`: for `c < 7`, column `c` of `Panel.bill` on `Cube16B8.data` is the sum of the
  amounts at the offsets `i ≤ j+b` with `min 6 i = c` (one offset below six, all from six up at six).
* `debtColumn`: `rightBill j b i v` is the maximum over `h ≤ b` of the amount at offset `i`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)
open Send.Sleep.PackedRates (code combine extract ready exactRounded)
open Fallback (peakEq)

open Finset

/-- The amount of `Cube16B8.data` at block `(j+b, b, h)` and offset `v·(j+b+1)+i`. -/
def amt (j b v h i : ℕ) : ℕ :=
  WarmCore.amount (WarmCore.Cube16B8.data (j+b) b h) (v*(j+b+1)+i)

/-- The packed hot signal of moment class `c` at total count `N`. -/
def signalAt (q N y c : ℕ) : ℕ :=
  extract ((2048 + (8 <<< 4096))^(q-(c+N)) * PackedRates.code c) y *
    2048^(min q (c+N))

theorem hotSignal (q s p y c : ℕ) :
    hotRead q s p y c = signalAt q (s+p) y c := by
  unfold hotRead hotVector signalAt PackedRates.combine
  rw [Nat.sub_sub_eq_min, ← Nat.add_assoc]
  simp

theorem accSum (f : ℕ → ℕ) (n : ℕ) : WarmCore.Token.accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [WarmCore.Token.accumulate, ih, sum_range_succ]

theorem panelColumn (j b v h c : ℕ) (hc : c < 7) :
    Lag.Horner.Panel.bill WarmCore.Cube16B8.data j b h v c =
      ∑ i ∈ range (j+b+1), if min 6 i = c then amt j b v h i else 0 := by
  unfold Lag.Horner.Panel.bill
  by_cases h6 : c < 6
  · rw [if_pos h6]
    have e : ∀ i, (min 6 i = c ↔ c = i) := fun i => by omega
    simp only [e]
    rw [sum_ite_eq]
    by_cases hj : c ≤ j+b
    · rw [if_pos hj, if_pos (mem_range.mpr (by omega))]
      rfl
    · rw [if_neg hj, if_neg (by rw [mem_range]; omega)]
  · obtain rfl : c = 6 := by omega
    rw [if_neg (by omega), accSum]
    apply sum_congr rfl
    intro i _
    have e : (min 6 i = 6 ↔ 6 ≤ i) := by omega
    simp only [e]
    rfl

theorem debtColumn (j b i v : ℕ) :
    rightBill j b i v = (range (b+1)).sup (fun h => amt j b v h i) := by
  rw [rightBill, peakEq]
  rfl

#print axioms hotSignal
#print axioms panelColumn
#print axioms debtColumn
