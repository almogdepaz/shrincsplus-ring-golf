import Uniform2754IncompleteAreaFee
import Uniform2754IncompleteSideScale
import Uniform2754IncompleteSideReplayMirror
import Uniform2754IncompleteSideMirror
import Uniform2754IncompletePrefixSideBudget
/-!
The area unit total from the integer area sides.

`areaSide` evaluates one side with the integer fee `areaFee`.  `bonusMirror` shows that the area
bonus is unchanged by reflecting the source and the start, so the right bill on the flipped band
is the left-type side at start `2048 - y - L`.  `areaGenerated` bounds `unitTotal` for the area
rate by `cap` from one integer inequality: the sum over starts of the products of the two integer
sides is at most `cap * scale^2`.  This replaces the arc tables of `Backward.UnitCheck`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

/-- One integer area side with gap `g` and stop `y`. -/
def areaSide (m L h P Q : ℕ) (I E : ℕ → ℕ → ℕ) (g y scale : ℕ) : ℕ :=
  evaluate _root_.Uniform2754.SideEval.start (areaFee m L h P Q I E y) g y scale

theorem reflectSum (L : ℕ) (y : ℤ) (w : Spot) (i : ℕ) (age : w.1 < 11) :
    (∑ a ∈ Icc 0 ((L:ℤ)*size i), exactFollow y (reflectSpot w) (i,a)) =
      ∑ a ∈ Icc 0 ((L:ℤ)*size i), exactFollow (2048-y-L) w (i,a) := by
  refine sum_bij' (fun a _ => (L:ℤ)*size i - a) (fun a _ => (L:ℤ)*size i - a) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_Icc] at ha ⊢; omega
  · intro a ha; rw [mem_Icc] at ha ⊢; omega
  · intro a _; ring
  · intro a _; ring
  intro a _
  have e := oppositeCount (L:ℤ) (2048-y-L) w i ((L:ℤ)*size i - a) age
  rw [show (2048:ℤ)-(2048-y-L)-L = y by ring,sub_sub_cancel] at e
  exact e

theorem bonusMirror (v : Tilt q t (Secondary.height t L) L) (R : Roots) (r : ℕ) (p x : ℚ)
    (y : ℤ) (w : Spot) (age : w.1 < 11) (pos : 0 < L) :
    spotBonus (L:=L) exactFollow v R r p x y (reflectSpot w) =
      spotBonus (L:=L) exactFollow v R r p x (2048-y-L) w := by
  have age' : (reflectSpot w).1 < 11 := age
  rw [areaAtHeight v R r p x y _ age' pos,areaAtHeight v R r p x (2048-y-L) w age pos]
  refine congrArg ((1:ℚ) + ·) (sum_congr rfl fun i hi => ?_)
  have small := (smallLayer t L i (mem_range.mp hi)).trans (by decide : (513:ℤ) ≤ 2049)
  unfold bonusLayer
  dsimp only
  have lev : (reflectSpot w).1 = w.1 := rfl
  rw [←layerSum y (reflectSpot w) i _ age' small,←layerSum (2048-y-L) w i _ age small,
    reflectSum L y w i age]
  have e0 := oppositeCount (L:ℤ) (2048-y-L) w i 0 age
  have eN := oppositeCount (L:ℤ) (2048-y-L) w i ((L:ℤ)*size i) age
  rw [show (2048:ℤ)-(2048-y-L)-L = y by ring, sub_zero] at e0
  rw [show (2048:ℤ)-(2048-y-L)-L = y by ring, sub_self] at eN
  rw [e0,eN]
  ring

theorem areaGenerated (m q L : ℕ) (v : Tilt q t (Secondary.height t L) L) (R : Roots)
    (r P Q : ℕ) (x : ℚ) (I E : ℕ → ℕ → ℕ) (scale : ℕ) (cap : ℚ)
    (hl : 1 ≤ L) (hQ : 0 < Q) (hx : 0 ≤ x) (spos : 0 < scale)
    (hI : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (I j i : ℚ)/Q)
    (hE : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (E j i : ℚ)/Q)
    (bill : ((∑ y ∈ Icc (0:ℤ) (2048-L),
        areaSide m L (Secondary.height t L) P Q I E (L-1) y.toNat scale *
        areaSide m L (Secondary.height t L) P Q I E L (2048-y.toNat-L) scale : ℕ) : ℚ) ≤
      cap * (scale:ℚ)^2) :
    unitTotal m q L ((P:ℚ)/1000) (spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x) ≤ cap := by
  have pos : 0 < L := hl
  have pp : (0:ℚ) ≤ (P:ℚ)/1000 := by positivity
  have one (y : ℤ) (z : Spot) : 1 ≤ spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x y z :=
    spotOne (fun _ _ _ => exactFollowNN _ _ _) v R r pp hx y z
  have nn (y : ℤ) := unitNN m pp (one y)
  let S := Icc (0:ℤ) (2048-L)
  let l := fun y : ℤ => areaSide m L (Secondary.height t L) P Q I E (L-1) y.toNat scale
  let rt := fun y : ℤ => areaSide m L (Secondary.height t L) P Q I E L (2048-y.toNat-L) scale
  unfold unitTotal
  refine le_trans (sum_le_sum fun y hy => ?_) (scaledBill S l rt spos bill)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  have yN : ((y.toNat:ℕ):ℤ) = y := Int.toNat_of_nonneg lo
  have lcap := generatedBound (g := L-1) (y := y.toNat) (by omega) spos (nn (y.toNat:ℤ))
    (areaPrices m L v R r P Q x I E y.toNat pos hQ (by omega) hI hE) (q+2) 0 0 (Nat.zero_le _)
  have rcap := generatedBound (g := L) (y := 2048-y.toNat-L) (by omega) spos
    (nn ((2048-y.toNat-L : ℕ):ℤ))
    (areaPrices m L v R r P Q x I E (2048-y.toNat-L) pos hQ (by omega) hI hE)
    (q+2) 0 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_sub] at lcap rcap
  change _ ≤ ((l y : ℕ) : ℚ) / scale at lcap
  change _ ≤ ((rt y : ℕ) : ℚ) / scale at rcap
  have ln : ((L-1:ℕ):ℤ) = (L:ℤ)-1 := by omega
  have rn : ((2048-y.toNat-L:ℕ):ℤ) = 2048-y-L := by omega
  rw [ln,yN] at lcap
  rw [rn] at rcap
  have right : rightBill q L (fun y => unitFee m ((P:ℚ)/1000)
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
  rw [right]
  unfold leftBill
  refine mul_le_mul lcap rcap (replayNN _ _ _ _ _ (nn _) _ _ _) (by positivity)

#print axioms reflectSum
#print axioms bonusMirror
#print axioms areaGenerated
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
