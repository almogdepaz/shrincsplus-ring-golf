import Uniform2754IncompleteAreaGenerated
import Uniform2754IncompleteAreaBlockPrices
import Uniform2754IncompleteAreaForwardBill
/-!
The area unit total from forward tables over blocks of starts (docs/reduction/AreaBlocks2752.md).

`areaBlockGenerated` is the analogue of `areaGenerated` with the backward `evaluate` sides
replaced by forward tables.  Every start `y` lies in a block that starts at `lo y` and has area
length `len y` (`lo y ≤ y`, `y + L ≤ lo y + len y`).  The block's fee is
`areaFee m (len y) h P Q I E (lo y)`, which prices the rate at `y` by `blockPrices`.  `FL (lo y)` is
the block's left table (gap `L - 1`) and `FR (lo y)` its right table (gap `L`, for the mirrored
stop `2048 - y - L`).  Each must satisfy `FwdOK` up to the stop it is read at.  The bill is the sum
over starts of `fwdOut` left times `fwdOut` right.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

theorem areaBlockGenerated (m q L : ℕ) (v : Tilt q t (Secondary.height t L) L) (R : Roots)
    (r P Q : ℕ) (x : ℚ) (I E : ℕ → ℕ → ℕ) (scale : ℕ) (cap : ℚ)
    (lo len : ℕ → ℕ) (FL FR : ℕ → ℕ → ℕ → ℕ)
    (hl : 1 ≤ L) (hQ : 0 < Q) (hx : 0 ≤ x) (spos : 0 < scale)
    (hI : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (I j i : ℚ)/Q)
    (hE : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (E j i : ℚ)/Q)
    (hEI : ∀ j < 11, ∀ i < Secondary.height t L, E j i ≤ I j i)
    (blk : ∀ y ≤ 2048 - L, lo y ≤ y ∧ y + L ≤ lo y + len y ∧
      ∀ i < Secondary.height t L, (len y : ℤ)*size i+1 ≤ 2049)
    (left : ∀ y ≤ 2048 - L,
      FwdOK (areaFee m (len y) (Secondary.height t L) P Q I E (lo y)) (FL (lo y)) (L-1) y scale)
    (right : ∀ y ≤ 2048 - L,
      FwdOK (areaFee m (len y) (Secondary.height t L) P Q I E (lo y)) (FR (lo y)) L y scale)
    (bill : ((∑ y ∈ Icc (0:ℤ) (2048-L),
        fwdOut (FL (lo y.toNat)) scale y.toNat *
        fwdOut (FR (lo (2048-y.toNat-L))) scale (2048-y.toNat-L) : ℕ) : ℚ) ≤
      cap * (scale:ℚ)^2) :
    unitTotal m q L ((P:ℚ)/1000) (spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x) ≤ cap := by
  have pos : 0 < L := hl
  have pp : (0:ℚ) ≤ (P:ℚ)/1000 := by positivity
  have one (y : ℤ) (z : Spot) : 1 ≤ spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x y z :=
    spotOne (fun _ _ _ => exactFollowNN _ _ _) v R r pp hx y z
  have nn (y : ℤ) := unitNN m pp (one y)
  let S := Icc (0:ℤ) (2048-L)
  let l := fun y : ℤ => fwdOut (FL (lo y.toNat)) scale y.toNat
  let rt := fun y : ℤ => fwdOut (FR (lo (2048-y.toNat-L))) scale (2048-y.toNat-L)
  unfold unitTotal
  refine le_trans (sum_le_sum fun y hy => ?_) (scaledBill S l rt spos bill)
  obtain ⟨y0,y1⟩ := mem_Icc.mp hy
  have yN : ((y.toNat:ℕ):ℤ) = y := Int.toNat_of_nonneg y0
  have yle : y.toNat ≤ 2048 - L := by omega
  have yle' : 2048 - y.toNat - L ≤ 2048 - L := by omega
  obtain ⟨b1,b2,b3⟩ := blk _ yle
  obtain ⟨c1,c2,c3⟩ := blk _ yle'
  have lp := blockPrices m L (len y.toNat) v R r P Q x I E y.toNat (lo y.toNat) pos hQ
    (by omega) hI hE hEI b1 b2 b3
  have rp := blockPrices m L (len (2048-y.toNat-L)) v R r P Q x I E (2048-y.toNat-L)
    (lo (2048-y.toNat-L)) pos hQ (by omega) hI hE hEI c1 c2 c3
  have lcap := forwardBill (FL (lo y.toNat)) _ _ (L-1) y.toNat scale (q+2) (by omega) spos
    (nn (y.toNat:ℤ)) lp (left _ yle)
  have rcap := forwardBill (FR (lo (2048-y.toNat-L))) _ _ L (2048-y.toNat-L) scale (q+2)
    (by omega) spos (nn ((2048-y.toNat-L : ℕ):ℤ)) rp (right _ yle')
  change _ ≤ ((l y : ℕ) : ℚ) / scale at lcap
  change _ ≤ ((rt y : ℕ) : ℚ) / scale at rcap
  have ln : ((L-1:ℕ):ℤ) = (L:ℤ)-1 := by omega
  have rn : ((2048-y.toNat-L:ℕ):ℤ) = 2048-y-L := by omega
  rw [ln,yN] at lcap
  rw [rn] at rcap
  have rightEq : rightBill q L (fun y => unitFee m ((P:ℚ)/1000)
        (spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x y)) y =
      sideReplay (intervals.side (2048-y-L)) (slotsHere 1 11) L (2048-y-L)
        (unitFee m ((P:ℚ)/1000) (spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x (2048-y-L)))
        (q+2) (-1) 0 := by
    unfold rightBill
    apply mirroredReplay
    intro u hu
    have age := ((slotsMem u).mp hu).1
    have b := bonusMirror v R r ((P:ℚ)/1000) x y (reflectSpot u) age pos
    rw [reflect_twice] at b
    simp only [unitFee,reflectedBasic,show (reflectSpot u).1 = u.1 by rfl,b]
  rw [rightEq]
  unfold leftBill
  refine mul_le_mul lcap rcap (replayNN _ _ _ _ _ (nn _) _ _ _) (by positivity)

#print axioms areaBlockGenerated
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
