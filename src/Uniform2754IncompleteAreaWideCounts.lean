import Uniform2754IncompleteAreaWidePack
import Uniform2754IncompleteAreaFee
/-!
The packed area counts of `Uniform2754IncompleteAreaWidePack` are the area units: `bankEq` proves
that the digit `d` of `areaBank` at level `j` is `areaUnits L h (e+d) (j,x) I E` for the endpoint
`e = (2x+1)·2^(10-j)`.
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

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval.Wide (phase areaSpan areaQuot areaMass areaEnds areaBank)

/-- The interval start at distance `d` from the endpoint of `(j,x)`, reduced mod 2049. -/
theorem startMod (j i x d : ℕ) (hj : j ≤ 10) :
    ((intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i) % 2049) =
      (((phase d i + (2049-areaSpan j i)) % 2049 : ℕ):ℤ) := by
  have e : intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i =
      -(((2^(11-j+i) : ℕ):ℤ)) - ((d*2^i : ℕ):ℤ) - 1024 := by
    simp only [intervalStart,size]
    push_cast
    rw [show 10-j+i = (10-j)+i from rfl,show 11-j+i = (10-j)+i+1 by omega,pow_add,pow_add]
    ring
  rw [e]
  unfold phase areaSpan
  generalize 2^(11-j+i) = P
  generalize d*2^i = D
  omega

theorem massDigit (L j i x d : ℕ) (hj : j ≤ 10) :
    let a := (phase d i + (2049-areaSpan j i)) % 2049
    layerMass (11+i-j) (intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i)
        ((L:ℤ)*size i) =
      (L*2^i+1)*areaQuot j i +
        (min (L*2^i+1-a) (areaSpan j i) + min (L*2^i+1) (a+areaSpan j i-2049)) := by
  intro a
  have hs := Uniform2754.SideEval.Wide.spanLt j i
  have ha : a < 2049 := Nat.mod_lt _ (by decide)
  have st := startMod j i x d hj
  have n : 11+i-j = 11-j+i := by omega
  simp only [layerMass,countHits,n,size]
  have sp : ((2:ℤ)^(11-j+i)) % 2049 = ((areaSpan j i : ℕ):ℤ) := by
    unfold areaSpan; push_cast; rfl
  have qt : (2:ℕ)^(11-j+i) / 2049 = areaQuot j i := rfl
  rw [sp,st,qt,if_neg (by omega)]
  have tn : ((L:ℤ)*2^i+1).toNat = L*2^i+1 := by
    rw [show ((L:ℤ)*2^i+1) = ((L*2^i+1 : ℕ):ℤ) by push_cast; rfl]; rfl
  rw [tn]
  generalize L*2^i = N at *
  push_cast
  congr 1
  omega

theorem endsDigit (L j i x d : ℕ) (hj : j ≤ 10) :
    let a := (phase d i + (2049-areaSpan j i)) % 2049
    endCount L (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i =
      2*areaQuot j i + (if (2049-a) % 2049 < areaSpan j i then 1 else 0) +
        (if (L*2^i+2049-a) % 2049 < areaSpan j i then 1 else 0) := by
  intro a
  have hs := Uniform2754.SideEval.Wide.spanLt j i
  have ha : a < 2049 := Nat.mod_lt _ (by decide)
  have st := startMod j i x d hj
  have n : 11+i-j = 11-j+i := by omega
  simp only [endCount,residueCount,n,size]
  have sp : ((2:ℤ)^(11-j+i)) % 2049 = ((areaSpan j i : ℕ):ℤ) := by
    unfold areaSpan; push_cast; rfl
  have qt : (2:ℕ)^(11-j+i) / 2049 = areaQuot j i := rfl
  rw [sp,qt]
  have c1 : (0-intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i) % 2049 =
      (((2049-a) % 2049 : ℕ):ℤ) := by
    have := Int.emod_emod_of_dvd (intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i)
      (dvd_refl (2049:ℤ))
    omega
  have c2 : ((L:ℤ)*2^i-intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i) % 2049 =
      (((L*2^i+2049-a) % 2049 : ℕ):ℤ) := by
    have := Int.emod_emod_of_dvd (intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i)
      (dvd_refl (2049:ℤ))
    have e : (L:ℤ)*2^i = ((L*2^i : ℕ):ℤ) := by push_cast; ring
    rw [e]
    generalize L*2^i = N at *
    omega
  rw [c1,c2]
  simp only [Nat.cast_lt]
  split_ifs <;> omega

variable {w n : ℕ}

theorem bankEq (hw : 17 ≤ w) (hn : n ≤ 2048) {L : ℕ} (pos : 0 < L) (I E : ℕ → ℕ → ℕ)
    (j x : ℕ) (hj : j ≤ 10) (h : ℕ) (hl : ∀ i < h, L*2^i ≤ 2048) :
    areaBank w n L I E j h = Uniform2754.SideEval.Wide.vec w n (fun d =>
      areaUnits L h (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) I E) := by
  induction h with
  | zero => simp [areaBank,areaUnits,Uniform2754.SideEval.Wide.vec,Alias29.Radix.encode]
  | succ i ih =>
    have li := hl i (Nat.lt_succ_self _)
    have mass : areaMass w n L j i = Uniform2754.SideEval.Wide.vec w n (fun d =>
        layerMass (11+i-j) (intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i)
          ((L:ℤ)*size i)) := by
      rw [areaMass,Uniform2754.SideEval.Wide.hitsGen hw hn j i li,
        Uniform2754.SideEval.Wide.constEq hw,Uniform2754.SideEval.Wide.plus]
      exact Uniform2754.SideEval.Wide.same fun d _ => (massDigit L j i x d hj).symm
    have ends : areaEnds w n L j i = Uniform2754.SideEval.Wide.vec w n (fun d =>
        endCount L (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i) := by
      rw [Uniform2754.SideEval.Wide.endsVec hw hn j i li]
      exact Uniform2754.SideEval.Wide.same fun d _ => (endsDigit L j i x d hj).symm
    have small : (L:ℤ)*size i+1 ≤ 2049 := by
      simp only [size]
      exact_mod_cast (show L*2^i+1 ≤ 2049 by omega)
    rw [areaBank,ih (fun k hk => hl k (Nat.lt_succ_of_lt hk)),mass,ends,
      Uniform2754.SideEval.Wide.minus
        (f := fun d => layerMass (11+i-j) (intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i)
          ((L:ℤ)*size i))
        (g := fun d => endCount L (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i)
        (fun d _ => endsLe L _ _ i pos small),
      mul_comm _ (I j i),mul_comm _ (E j i),Uniform2754.SideEval.Wide.times,
      Uniform2754.SideEval.Wide.times,Uniform2754.SideEval.Wide.plus,
      Uniform2754.SideEval.Wide.plus]
    refine Uniform2754.SideEval.Wide.same fun d _ => ?_
    simp only [areaUnits,sum_range_succ]
    ring

#print axioms bankEq
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
