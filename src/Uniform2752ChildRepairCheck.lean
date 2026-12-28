import Uniform2752ChildOffsets
import Alias29PortCostSound

/-!
Statement and proofs; built by the lead before landing.

Child repair (docs/reduction/ChildRepairOffsets.md, CHECKLIST 1.3a): the Boolean line check with a
tangent offset, run on the points of the child grid. Parametric: no tables.

* `Line.checkOff m k l s q`: at every point `(p, g)` of the point list `q` (grid point `s, s+1, …`),
  `g * scale + slope * m * k s ≤ intercept + p * slope`, in `ℕ` (no truncated subtraction).
* `Line.checkOff_sound`: if `q` lists the points `n, …, E` of a cost `c` (`Alias29.SearchCost.Sq`,
  `c t * S ≤ g`) and the check passes, then `c i ≤ l.f S (pairs i - m * k i)` for `n ≤ i ≤ E`.
* `lineOK_of_grid`: on the child grid `grid Nat.mul zn C A B` from point `2`, the check gives
  `LineOK S l k m C (cost z A B)` (`Uniform2752ChildOffsets`), the hypothesis of `envelopeK`/`linear`.
* `approvedOff m k q ls`: every line of `ls` has positive scale and passes `checkOff` from point `2`;
  `approvedOff_sound` gives both facts for every index, in the form `linear` takes.
* `Line.checkPl` is the check without offset; `checkOff_zero`: at `k = 0` the offset check is
  `checkPl`. (Its clauses are copied from the private 2,753 `Line.check`; that module is not on
  main, so no equation between the two is proved here.)
`S` is `Alias29.SearchCost.S` throughout. Namespace `Uniform2752.Reuse`.
-/
set_option autoImplicit false

namespace Uniform2752.Reuse
open Alias29.SearchCost (Pl Sq cost grid)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-- The line check without offset: `g * scale ≤ intercept + p * slope` at every point. -/
def Line.checkPl (l : Line) : Pl → Bool
  | .nil => true
  | .cons p g t => Nat.ble (g * l.scale) (l.intercept + p * l.slope) && l.checkPl t

/-- The line check with offset `k`, the first point of the list being grid point `s`:
`g * scale + slope * m * k s ≤ intercept + p * slope`. -/
def Line.checkOff (m : ℕ) (k : ℕ → ℕ) (l : Line) : ℕ → Pl → Bool
  | _, .nil => true
  | s, .cons p g t => Nat.ble (g * l.scale + l.slope * m * k s) (l.intercept + p * l.slope) &&
      l.checkOff m k (s + 1) t

/-- At `k = 0` the offset check is the plain check. -/
theorem checkOff_zero (m : ℕ) (l : Line) :
    ∀ (s : ℕ) (q : Pl), l.checkOff m (fun _ => 0) s q = l.checkPl q := by
  intro s q
  induction q generalizing s with
  | nil => rfl
  | cons p g t ih => simp only [Line.checkOff, Line.checkPl, Nat.mul_zero, Nat.add_zero, ih]

/-- Soundness of `checkOff` on a point list of the cost `c` from grid point `n` to `E`. -/
theorem Line.checkOff_sound (l : Line) (pos : 0 < l.scale) (m : ℕ) (k : ℕ → ℕ) {E : ℕ}
    {c : ℕ → ℝ} {q : Pl} {n : ℕ} (sq : Sq Nat.mul E c n q) (test : l.checkOff m k n q = true) :
    ∀ i, n ≤ i → i ≤ E →
      c i ≤ Line.f Alias29.SearchCost.S l ((pairs i : ℝ) - (m : ℝ) * (k i : ℝ)) := by
  induction q generalizing n with
  | nil => rw [Sq] at sq; intro i a b; omega
  | cons p y t ih =>
    rw [Sq] at sq
    rw [Line.checkOff, Bool.and_eq_true] at test
    intro i a b
    rcases a.eq_or_lt with eq | lt
    · subst i
      have ep : p = pairs n := sq.2.1
      have r : y * l.scale + l.slope * m * k n ≤ l.intercept + p * l.slope :=
        Nat.le_of_ble_eq_true test.1
      have er : (y : ℝ) * l.scale + l.slope * m * k n ≤ (l.intercept : ℝ) + p * l.slope := by
        exact_mod_cast r
      rw [ep] at er
      have sp := Alias29.SearchCost.S_pos
      have hp : 0 < (l.scale : ℝ) := by exact_mod_cast pos
      have h1 := mul_le_mul_of_nonneg_right sq.2.2.1 hp.le
      unfold Line.f
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
      nlinarith [h1, er]
    · exact ih sq.2.2.2 test.2 i lt b

/-- On the child grid, from point `2`, the offset check gives `LineOK` for the child cost. -/
theorem lineOK_of_grid {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * Alias29.SearchCost.S ≤ zn)
    {A B : List ℕ} {C : ℕ} (hC : 0 < C) (hA : C < A.length) (hB : C < B.length)
    (m : ℕ) (k : ℕ → ℕ) (l : Line) (pos : 0 < l.scale)
    (test : l.checkOff m k 2 (grid Nat.mul zn C A B) = true) :
    LineOK Alias29.SearchCost.S l k m C (cost z A B) := by
  intro i h2 hi
  exact l.checkOff_sound pos m k (Alias29.SearchCost.grid_ok Nat.mul hz hzn hC hA hB) test i h2
    (by omega)

/-- Every line has positive scale and passes the offset check from grid point `2`. -/
def approvedOff (m : ℕ) (k : ℕ → ℕ) (q : Pl) (ls : List Line) : Bool :=
  ls.all fun l => decide (0 < l.scale) && l.checkOff m k 2 q

theorem approvedOff_sound {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * Alias29.SearchCost.S ≤ zn)
    {A B : List ℕ} {C : ℕ} (hC : 0 < C) (hA : C < A.length) (hB : C < B.length)
    {m : ℕ} {k : ℕ → ℕ} {ls : List Line}
    (app : approvedOff m k (grid Nat.mul zn C A B) ls = true) :
    ∀ i < ls.length, 0 < (pick ls i).scale ∧
      LineOK Alias29.SearchCost.S (pick ls i) k m C (cost z A B) := by
  intro i hi
  have mem : pick ls i ∈ ls := by
    unfold pick
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.getElem_mem _
  have ok := List.all_eq_true.mp app _ mem
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1, lineOK_of_grid hz hzn hC hA hB m k _ ok.1 ok.2⟩

#print axioms checkOff_zero
#print axioms Line.checkOff_sound
#print axioms lineOK_of_grid
#print axioms approvedOff_sound

end
end Uniform2752.Reuse
