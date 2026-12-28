import Uniform2754ChainThreeLabelFold
import Uniform2754ChainThreeRowCore
/-!
Bridge from the import-free shape sum of `Uniform2754ChainThreeRowCore` to the
shape sum inside `shapeSubtotal`, and `rowOfCore`: a row of the `byGrid` bound
from cell values checked against the core copy.

Caps are given on natural coordinates (`ThreeRowCore.CapsL`, read through
`coord`), so a cell check needs only the core module.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset
noncomputable section
namespace Grant
namespace Project

open ThreeRowCore

/-- Natural coordinates of a shape. -/
def coord : Shape → ℕ × Option (ℕ × ℕ)
  | ⟨e, none⟩ => (e.val, none)
  | ⟨e, some ⟨i,x⟩⟩ => (e.val, some (i.val, x.val))

theorem coord_fst (q : Shape) : (coord q).1 = q.1.val := by
  rcases q with ⟨e, _ | ⟨i,x⟩⟩ <;> rfl

theorem listSum_range (f : ℕ → ℚ) : ∀ n, ∑ x ∈ range n, f x = ((List.range n).map f).sum
  | 0 => by simp
  | n+1 => by
    rw [sum_range_succ, listSum_range f n, List.range_succ, List.map_append, List.sum_append]
    simp

theorem sumShape (h : ℕ → Option (ℕ × ℕ) → ℚ) :
    ∑ q : Shape, h (coord q).1 (coord q).2 = sumShapes h := by
  have mk : ∀ e : Fin 4, ∑ m : Option (Mark e.val), h (coord ⟨e,m⟩).1 (coord ⟨e,m⟩).2 =
      h e.val none + ((List.range (8-e.val+1)).map fun i =>
        ((List.range (2^i/2+1)).map fun x => h e.val (some (i,x))).sum).sum := by
    intro e
    rw [Fintype.sum_option]
    congr 1
    rw [Fintype.sum_sigma, ← listSum_range, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [← listSum_range, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [Fintype.sum_sigma, sum_congr rfl fun e _ => mk e]
  unfold sumShapes
  rw [← listSum_range, ← Fin.sum_univ_eq_sum_range]

theorem capL_eq (i : Fin 25) : capL (i.val+4) = Ordinary2754.cap (i.val+4) := by
  fin_cases i <;> rfl

theorem windowCore (q z : ℕ) : ∀ n w, windowL q z n w = Contacts.Wave.window q z n w
  | 0, _ => rfl
  | n+1, w => by
    show min w (min (boundL z (n+1)) (if w ≤ 1024 then (q + windowL q z n (2*w))/2 else w)) = _
    rw [windowCore q z n (2*w)]
    rfl

theorem longGoalCore (q z t J : ℕ) : longGoalL q z t J = Contacts.Wave.longGoal q z t J := by
  unfold longGoalL Contacts.Wave.longGoal residualL Contacts.Wave.residual
  by_cases h : t + 11 = 46
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, windowCore]

theorem neededCore (n : ℕ) (j : Fin 44) (e : ℕ) (hn : capL n = Ordinary2754.cap n) :
    neededL n j.val e = needed' n j e := by
  unfold neededL needed'
  by_cases hc : j.val ∈ ([19,23,25,26,27] : List ℕ)
  · rw [if_pos hc, if_pos hc]
  rw [if_neg hc, if_neg hc, hn]
  unfold demandL demand
  by_cases he : e = 0
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he, longGoalCore]

theorem fractionCore (n : ℕ) (j : Fin 44) (q : Shape) (hn : capL n = Ordinary2754.cap n) :
    fractionL n j.val (coord q).1 (coord q).2 = fractionS n j q := by
  rcases q with ⟨e, _ | ⟨i,x⟩⟩
  · show (if neededL n j.val e.val = 0 then 1 else 0) = _
    rw [neededCore n j e.val hn]
    rfl
  · show (if neededL n j.val e.val = 0 then 0 else pointL (neededL n j.val e.val) e.val i.val x.val) = _
    rw [neededCore n j e.val hn]
    rfl

theorem nearCore (s : Fin 3) : nearL s.val = Ordinary2754.Triple.near s := by
  fin_cases s <;> simp [nearL, Ordinary2754.Triple.near]

theorem costCore (n : ℕ) (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (q : Shape)
    (hn : capL n = Ordinary2754.cap n) :
    costL n j.val s.val k.val (coord q).1 (coord q).2 = costS n j s hj k q := by
  unfold costL
  rw [fractionCore n j q hn, nearCore]
  rfl

theorem multCore (n : ℕ) (q : Shape) : multL n (coord q).2 = Opening.mult n q := by
  rcases q with ⟨e, _ | ⟨i,x⟩⟩ <;> rfl

theorem feasibleCore (j : Fin 44) (s k : Fin 3) (q : Shape) :
    feasibleL j.val s.val k.val (coord q).1 (coord q).2 ↔ feasibleS j s k q := by
  have hs : s.val = 2 ↔ s = 2 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  rcases q with ⟨e, _ | ⟨i,x⟩⟩
  · show (6 ≤ k.val+j.val ∨ s.val = 2) ↔ (6 ≤ k.val+j.val ∨ s = 2)
    rw [hs]
  · show ((6 ≤ k.val+j.val ∨ s.val = 2) ∧ 6 ≤ k.val+(j.val+e.val)+i.val) ↔
      ((6 ≤ k.val+j.val ∨ s = 2) ∧ 6 ≤ k.val+(j.val+e.val)+i.val)
    rw [hs]

theorem eligibleCore (n : ℕ) (j : Fin 44) (s k : Fin 3) (q : Shape)
    (hn : capL n = Ordinary2754.cap n) :
    eligibleL n j.val s.val k.val (coord q).1 (coord q).2 ↔ eligibleS n j s k q := by
  show (feasibleL j.val s.val k.val (coord q).1 (coord q).2 ∧
      0 < fractionL n j.val (coord q).1 (coord q).2 ∧ (coord q).1 ≤ 3 - j.val % 4) ↔
    (feasibleS j s k q ∧ 0 < fractionS n j q ∧ q.1.val ≤ remaining j)
  rw [feasibleCore, fractionCore n j q hn, coord_fst]
  rfl

namespace Opening

/-- Caps read from natural coordinates. -/
def capsOf (W : CapsL) : ShapeCaps := fun _ j k s q => W j.val k.val s.val (coord q).1 (coord q).2

/-- The shape sum inside `shapeSubtotal`. -/
def innerS (W : ShapeCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) : ℚ :=
  ∑ s : Fin 3, ∑ q : Shape, mult (i.val+4) q *
    (costS (i.val+4) j s hj k q * (if eligibleS (i.val+4) j s k q then W i j k s q else 0))

theorem innerEq (W : CapsL) (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :
    innerS (capsOf W) i j k hj = innerL W (i.val+4) j.val k.val := by
  have hn := capL_eq i
  have h (s : Fin 3) : (∑ q : Shape, mult (i.val+4) q * (costS (i.val+4) j s hj k q *
      (if eligibleS (i.val+4) j s k q then capsOf W i j k s q else 0))) =
      sumShapes (termL W (i.val+4) j.val k.val s.val) := by
    rw [← sumShape]
    refine sum_congr rfl fun q _ => ?_
    unfold termL
    rw [multCore, costCore (i.val+4) j s hj k q hn]
    by_cases he : eligibleS (i.val+4) j s k q
    · rw [if_pos he, if_pos ((eligibleCore (i.val+4) j s k q hn).mpr he)]
      rfl
    · rw [if_neg he, if_neg (fun h' => he ((eligibleCore (i.val+4) j s k q hn).mp h'))]
  unfold innerS innerL
  rw [Fin.sum_univ_three, h 0, h 1, h 2]
  rfl

/-- A row of the `byGrid` bound from cell values of the core shape sum. -/
theorem rowOfCore (W : CapsL) (i : Fin 25) (L : ℕ → ℕ → ℚ)
    (cells : ∀ j k, active j k → innerL W (i.val+4) j.val k.val = L j.val k.val)
    (check : (∑ j, ∑ k, if active j k then
        max 0 (weight i k * ((i.val+4).descFactorial 3 * L j.val k.val) - tripleCell i j k)
      else 0) ≤ (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    (∑ j, ∑ k, overrun (lift (liftShape (capsOf W))) i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k := by
  apply shapeRow
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)) check
  unfold shapeOverrun
  by_cases h : active j k
  · rw [dif_pos h, if_pos h, ← cells j k h, ← innerEq W i j k h.1.2]
    rfl
  · rw [dif_neg h, if_neg h]

#print axioms sumShape
#print axioms capL_eq
#print axioms innerEq
#print axioms rowOfCore

end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
