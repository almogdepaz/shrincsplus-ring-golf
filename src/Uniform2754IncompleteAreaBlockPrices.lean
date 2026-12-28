import Uniform2754IncompleteAreaBlock
/-!
One fee for a block of starts (docs/reduction/AreaBlocks2752.md, §3).

`areaFeeMono`: `areaFee` grows with its units.  `blockPrices`: for `y0 ≤ y` and `y + L ≤ y0 + L'`,
with edge coefficients at most the interior ones and `L'·2^i + 1 ≤ 2049` on every layer, the area
rate at start `y` is priced by the fee of the area of length `L'` at start `y0` (`areaPrices` at `y`,
then `areaBlock` and `areaFeeMono`).  So one fee serves all the starts of a block.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {q t L : ℕ}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

theorem areaFeeMono (m L L' h h' P Q : ℕ) (I E : ℕ → ℕ → ℕ) (y y0 b value : ℕ)
    (le : areaUnits L h y ((_root_.Uniform2754.SideEval.decode b).1,
        ((_root_.Uniform2754.SideEval.decode b).2 : ℤ)) I E ≤
      areaUnits L' h' y0 ((_root_.Uniform2754.SideEval.decode b).1,
        ((_root_.Uniform2754.SideEval.decode b).2 : ℤ)) I E) :
    areaFee m L h P Q I E y b value ≤ areaFee m L' h' P Q I E y0 b value := by
  unfold areaFee
  dsimp only
  split
  · apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left le _
  · exact le_rfl

theorem blockPrices (m L L' : ℕ) (v : Tilt q t (Secondary.height t L) L) (R : Roots)
    (r P Q : ℕ) (x : ℚ) (I E : ℕ → ℕ → ℕ) (y y0 : ℕ)
    (pos : 0 < L) (hQ : 0 < Q) (small : y < 2048)
    (hI : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (I j i : ℚ)/Q)
    (hE : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (E j i : ℚ)/Q)
    (hEI : ∀ j < 11, ∀ i < Secondary.height t L, E j i ≤ I j i)
    (lo : y0 ≤ y) (hi : y + L ≤ y0 + L')
    (smallB : ∀ i < Secondary.height t L, (L':ℤ)*size i+1 ≤ 2049) :
    Prices (unitFee m ((P:ℚ)/1000) (spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x y))
      (areaFee m L' (Secondary.height t L) P Q I E y0) y := by
  intro z mem endLe val
  refine (areaPrices m L v R r P Q x I E y pos hQ small hI hE z mem endLe val).trans ?_
  apply Nat.cast_le.mpr
  apply areaFeeMono
  have age : (_root_.Uniform2754.SideEval.decode (endId z)).1 < 11 := by
    unfold _root_.Uniform2754.SideEval.decode
    omega
  exact areaBlock L L' _ (y:ℤ) (y0:ℤ) _ I E (fun i hi' => hEI _ age i hi') pos
    (by exact_mod_cast lo) (by exact_mod_cast hi) smallB

#print axioms areaFeeMono
#print axioms blockPrices
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
