import Uniform2754ChainThreeDecide
/-!
Two reductions of the three-grid `byGrid` premises.

1. Label fold. At the grid roles, `fraction'`, `cost'` and `eligible'` depend on
   the label of a positive grant atom only through `3 ≤ l`. For caps that also
   ignore the label, the sum over `Atom (i+4)` (4 + 506 (i+4) atoms) folds to a
   sum over the 510 label-free shapes, the positive ones weighted by `i+1`.
   `shapeRow` states one row of `bound` in this folded form.

2. Average caps. Only the head-bit average of a cap enters `byGrid`, so
   `byAverage` asks for `cap` on the average instead of pointwise in the head
   bits, with a flat (head-bit free) majorant `A`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset
noncomputable section

namespace Grant
namespace Project

/-- The marker of a positive grant atom. -/
abbrev Mark (e : ℕ) := Σ i : Fin (8-e+1), Fin (2^i.val/2+1)

/-- A grant atom with its label forgotten. -/
abbrev Shape := Σ e : Fin 4, Option (Mark e.val)

variable {n : ℕ}

def shape : Atom n → Shape
  | ⟨e, none⟩ => ⟨e, none⟩
  | ⟨e, some (_, m)⟩ => ⟨e, some m⟩

def fractionS (n : ℕ) (j : Fin 44) : Shape → ℚ
  | ⟨e, none⟩ => if needed' n j e.val = 0 then 1 else 0
  | ⟨e, some ⟨i,x⟩⟩ => if needed' n j e.val = 0 then 0 else point (needed' n j e.val) e.val i.val x.val

theorem fraction_shape (j : Fin 44) (p : Atom n) :
    fraction' j p.1.val p.2 = fractionS n j (shape p) := by
  rcases p with ⟨e, _ | ⟨l,i,x⟩⟩ <;> rfl

def costS (n : ℕ) (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (q : Shape) :=
  (Event.width k : ℚ) * 2^(cut j s hj).val * 2 * fractionS n j q

theorem cost_shape (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (p : Atom n) :
    cost' j s hj k p = costS n j s hj k (shape p) := by
  unfold cost' costS
  rw [fraction_shape]

def feasibleS (j : Fin 44) (s k : Fin 3) : Shape → Prop
  | ⟨_, none⟩ => 6 ≤ k.val+j.val ∨ s=2
  | ⟨e, some ⟨i,_⟩⟩ => (6 ≤ k.val+j.val ∨ s=2) ∧ 6 ≤ k.val+(j.val+e.val)+i.val

instance feasibleSDecidable (j : Fin 44) (s k : Fin 3) (q : Shape) :
    Decidable (feasibleS j s k q) :=
  match q with
  | ⟨_, none⟩ => decidable_of_iff (6 ≤ k.val+j.val ∨ s=2) Iff.rfl
  | ⟨e, some ⟨i,_⟩⟩ =>
    decidable_of_iff ((6 ≤ k.val+j.val ∨ s=2) ∧ 6 ≤ k.val+(j.val+e.val)+i.val) Iff.rfl

def eligibleS (n : ℕ) (j : Fin 44) (s k : Fin 3) (q : Shape) : Prop :=
  feasibleS j s k q ∧ 0 < fractionS n j q ∧ q.1.val ≤ remaining j

instance eligibleSDecidable (n : ℕ) (j : Fin 44) (s k : Fin 3) (q : Shape) :
    Decidable (eligibleS n j s k q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

namespace Opening

theorem eligible_none (i : Fin 25) (j : Fin 44) (s k : Fin 3) (e : Fin 4) :
    eligible' j s (roles i) k ⟨e, none⟩ ↔ eligibleS (i.val+4) j s k ⟨e, none⟩ := by
  simp only [eligible', eligibleS, feasible, feasibleS, fraction', fractionS, and_true]

theorem eligible_some (i : Fin 25) (j : Fin 44) (s k : Fin 3) (e : Fin 4)
    (l : Fin (i.val+4)) (m : Mark e.val) :
    eligible' j s (roles i) k ⟨e, some (l,m)⟩ ↔
      eligibleS (i.val+4) j s k ⟨e, some m⟩ ∧ 3 ≤ l.val := by
  have hr := (notRange (roles i) l).symm.trans (notRangeRoles i l)
  obtain ⟨a,x⟩ := m
  simp only [eligible', eligibleS, feasible, feasibleS, fraction', fractionS]
  rw [hr]
  tauto

theorem countSum (c : ℚ) : ∀ n : ℕ,
    ∑ x ∈ range n, (if 3 ≤ x then c else 0) = ((n-3 : ℕ) : ℚ) * c
  | 0 => by simp
  | n+1 => by
    rw [sum_range_succ, countSum c n]
    by_cases h : 3 ≤ n
    · rw [if_pos h, show n+1-3 = (n-3)+1 by omega]
      push_cast
      ring
    · rw [if_neg h, show n-3 = 0 by omega, show n+1-3 = 0 by omega]
      simp

/-- Multiplicity of a shape among the atoms whose label is not a role. -/
def mult (n : ℕ) : Shape → ℚ
  | ⟨_, none⟩ => 1
  | ⟨_, some _⟩ => ((n-3 : ℕ) : ℚ)

theorem labelFold (n : ℕ) (f : Atom n → ℚ) (G : Shape → ℚ)
    (hnone : ∀ e, f ⟨e, none⟩ = G ⟨e, none⟩)
    (hsome : ∀ e l m, f ⟨e, some (l,m)⟩ = if 3 ≤ l.val then G ⟨e, some m⟩ else 0) :
    ∑ p, f p = ∑ q, mult n q * G q := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, hnone]
  simp only [mult, one_mul, hsome]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  exact (Fin.sum_univ_eq_sum_range (fun x => if 3 ≤ x then G ⟨e, some m⟩ else 0) n).trans
    (countSum _ n)

/-- Caps on label-free shapes. -/
abbrev ShapeCaps := Fin 25 → Fin 44 → Fin 3 → Fin 3 → Shape → ℚ

def liftShape (W : ShapeCaps) : FlatCaps := fun i j k s p => W i j k s (shape p)

def shapeSubtotal (W : ShapeCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s : Fin 3, ∑ q : Shape, mult (i.val+4) q *
    (costS (i.val+4) j s h.1.2 k q * (if eligibleS (i.val+4) j s k q then W i j k s q else 0)))

theorem shapeSubtotal_eq (W : ShapeCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :
    flatSubtotal (liftShape W) i j k h = shapeSubtotal W i j k h := by
  unfold flatSubtotal shapeSubtotal liftShape
  congr 2
  refine sum_congr rfl fun s _ => ?_
  apply labelFold
  · intro e
    rw [cost_shape]
    exact congrArg _ (if_congr (eligible_none i j s k e) rfl rfl)
  · intro e l m
    rw [cost_shape]
    by_cases hl : 3 ≤ l.val
    · rw [if_pos hl]
      exact congrArg _ (if_congr ((eligible_some i j s k e l m).trans (and_iff_left hl)) rfl rfl)
    · rw [if_neg hl, if_neg (fun h' => hl ((eligible_some i j s k e l m).mp h').2), mul_zero]

def shapeOverrun (W : ShapeCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (shapeSubtotal W i j k h - tripleCell i j k) else 0

theorem shapeOverrun_eq (W : ShapeCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :
    flatOverrun (liftShape W) i j k = shapeOverrun W i j k := by
  unfold flatOverrun shapeOverrun
  by_cases h : active j k
  · rw [dif_pos h, dif_pos h, shapeSubtotal_eq]
  · rw [dif_neg h, dif_neg h]

/-- One row of `bound` in `byGrid`, at caps that ignore head bits and labels. -/
theorem shapeRow (W : ShapeCaps) (i : Fin 25)
    (h : (∑ j, ∑ k, shapeOverrun W i j k) ≤ (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    (∑ j, ∑ k, overrun (lift (liftShape W)) i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k := by
  apply boundRow
  simpa only [shapeOverrun_eq] using h

theorem weightNN (i : Fin 25) (k : Fin 3) : 0 ≤ weight i k := by
  unfold weight Load.commonPrice Load.common
  positivity

/-- `byGrid` with `cap` asked only on the head-bit average, against a flat majorant. -/
theorem byAverage (M : Menus) (A : FlatCaps)
    (cap : ∀ i j k (h : active j k) s p, eligible j s (roles i) k p →
      avg (fun r => gridSum s h.1.2 (roles i) k p r (M i j k h s).table) ≤ A i j k s p)
    (bound : ∀ i, (∑ j, ∑ k, flatOverrun A i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  let U : Caps := fun i j k s p r =>
    if h : active j k then gridSum s h.1.2 (roles i) k p r (M i j k h s).table else 0
  refine byGrid M U ?_ ?_
  · intro i j k h s p _ r
    simp only [U, dif_pos h, le_refl]
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  rw [overrun_eq]
  unfold overrun' flatOverrun
  by_cases h : active j k
  · rw [dif_pos h, dif_pos h]
    apply max_le_max le_rfl
    apply sub_le_sub_right
    unfold subtotal' flatSubtotal
    apply mul_le_mul_of_nonneg_left _ (weightNN i k)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun s _ => sum_le_sum fun p _ => ?_
    rw [← cost_eq]
    apply mul_le_mul_of_nonneg_left _ (costNN ..)
    by_cases e : eligible' j s (roles i) k p
    · rw [if_pos e, if_pos e]
      have q : U i j k s p = fun r => gridSum s h.1.2 (roles i) k p r (M i j k h s).table :=
        funext fun r => by simp only [U, dif_pos h]
      rw [q]
      exact cap i j k h s p ((eligible_iff ..).mpr e)
    · rw [if_neg e, if_neg e]
  · rw [dif_neg h, dif_neg h]

#print axioms labelFold
#print axioms shapeSubtotal_eq
#print axioms shapeRow
#print axioms byAverage

end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
