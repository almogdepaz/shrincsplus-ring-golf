import Uniform2752DigestStep

/-!
`Uniform2752DigestStep.Plan.law` and `remaining_of_plans` over any valid sheet whose digest
fields are the 2,752 ones (`acc = acc2752`, `wt`, `z1`, `z3`). The rows, the stage rates and the
level bounds `U` are parameters, so a sheet re-priced at new caps is a new instance.

* `Sheet.z_nonneg`, `Sheet.fresh_nonneg`, `Sheet.reused_nonneg`: from `Valid`.
* `Plan.BudgetOf S`: the two per-attempt bounds against `S`.
* `Plan.lawOf`: `S.Law p.frame j`.
* `remaining_of_plansOf`: `R * run ≤ R^(BUDGET_SIGN - a₀)`.
-/
set_option autoImplicit false

namespace Uniform2752.SheetParam
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame widthIndex)
open Uniform2752.Service.TariffRerun (Sheet)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752 acc2752)
open Uniform2752.DigestStep (Plan mode)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
set_option maxHeartbeats 800000

variable {S : Sheet}

theorem z_nonneg (hS : S.Valid) {i : ℕ} (hi : i < 16) : 0 ≤ S.z i := by
  have h := (pow_nonneg (zero_le_one.trans rate_one) _).trans (Sheet.row_bound hS i hi)
  exact_mod_cast h

theorem Sr_nonneg (l : ℕ) : 0 ≤ S.Sr l := by unfold Sheet.Sr; positivity

theorem rate_nonneg (l : ℕ) : 0 ≤ S.rate l := by unfold Sheet.rate; positivity

theorem fresh_nonneg (hS : S.Valid) {u : ℚ} (hu : 0 ≤ u) : 0 ≤ S.fresh u := by
  have z4 := z_nonneg hS (i:=4) (by decide); have z5 := z_nonneg hS (i:=5) (by decide)
  have z6 := z_nonneg hS (i:=6) (by decide); have z7 := z_nonneg hS (i:=7) (by decide)
  have z8 := z_nonneg hS (i:=8) (by decide); have z9 := z_nonneg hS (i:=9) (by decide)
  have z10 := z_nonneg hS (i:=10) (by decide); have z11 := z_nonneg hS (i:=11) (by decide)
  have z12 := z_nonneg hS (i:=12) (by decide); have z13 := z_nonneg hS (i:=13) (by decide)
  have z14 := z_nonneg hS (i:=14) (by decide)
  have s0 := Sr_nonneg (S:=S) 0; have s1 := Sr_nonneg (S:=S) 1
  have s2 := Sr_nonneg (S:=S) 2; have s3 := Sr_nonneg (S:=S) 3
  have r0 := rate_nonneg (S:=S) 0; have r1 := rate_nonneg (S:=S) 1
  have r2 := rate_nonneg (S:=S) 2; have r3 := rate_nonneg (S:=S) 3
  simp only [Sheet.fresh, Sheet.f, Sheet.sib, Sheet.zT, Sheet.zC]
  norm_num only
  apply_rules [add_nonneg, mul_nonneg, zero_le_one]

theorem reused_nonneg (hS : S.Valid) {u : ℚ} (hu : 0 ≤ u) : 0 ≤ S.reused u := by
  have z5 := z_nonneg hS (i:=5) (by decide)
  have z6 := z_nonneg hS (i:=6) (by decide); have z7 := z_nonneg hS (i:=7) (by decide)
  have z8 := z_nonneg hS (i:=8) (by decide); have z9 := z_nonneg hS (i:=9) (by decide)
  have z10 := z_nonneg hS (i:=10) (by decide); have z11 := z_nonneg hS (i:=11) (by decide)
  have z12 := z_nonneg hS (i:=12) (by decide); have z13 := z_nonneg hS (i:=13) (by decide)
  have z14 := z_nonneg hS (i:=14) (by decide)
  have s2 := Sr_nonneg (S:=S) 2; have s3 := Sr_nonneg (S:=S) 3
  have r2 := rate_nonneg (S:=S) 2; have r3 := rate_nonneg (S:=S) 3
  simp only [Sheet.reused, Sheet.f, Sheet.sib, Sheet.zT, Sheet.zC]
  norm_num only
  apply_rules [add_nonneg, mul_nonneg, zero_le_one]

theorem Uq_nonneg (hS : S.Valid) {j : ℕ} (hj : j ≤ 26) : 0 ≤ S.Uq j :=
  zero_le_one.trans (hS.2.1 j hj)

/-- The digest fields of a sheet are the 2,752 ones. -/
structure Digest (S : Sheet) : Prop where
  acc : S.acc = acc2752
  wt : S.wt = Uniform2754.Signing.wt
  z1 : S.z1 = Alt131.Z1
  z3 : S.z3 = Alt131.Z3

theorem s_acc : strict2752.acc = acc2752 := rfl
theorem s_wt : strict2752.wt = Uniform2754.Signing.wt := rfl
theorem s_z1 : strict2752.z1 = Alt131.Z1 := rfl
theorem s_z3 : strict2752.z3 = Alt131.Z3 := rfl

theorem digest_strict : Digest strict2752 := ⟨rfl, rfl, rfl, rfl⟩

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

namespace Plan
variable (p : Plan H Ω)

/-- The per-attempt cost bounds against a sheet `S`. -/
structure BudgetOf (S : Sheet) (u : ℚ) : Prop where
  fresh : ∀ a w, mode p.mark p.past a = .fresh w →
    p.cost u a ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ)
  old : ∀ a, mode p.mark p.past a = .old →
    p.cost u a ≤ ((S.z 15 * S.reused u : ℚ) : ℝ)

omit [Nonempty Ω] in
private theorem avg (u : ℚ) (kind : Uniform2754.Calls.Digest.Mode) (g : Frame H → ℝ) (b : ℝ)
    (law : ∀ a x, g (p.frame (a,x)) =
      if mode p.mark p.past a = kind then (p.play a x).pay (fun _ => u) else 0)
    (h : ∀ a, mode p.mark p.past a = kind → p.cost u a ≤ b) :
    (𝔼 a, g (p.frame a)) ≤ pr (fun a => mode p.mark p.past a = kind) * b := by
  rw [ex_prod,pr,expect_mul]
  refine expect_le_expect fun a _ => ?_
  by_cases e : mode p.mark p.past a = kind
  · simpa only [law,if_pos e,one_mul,Plan.cost] using h a e
  · simp [law,e]

/-- **`Plan.law` over a sheet**: the frame law at level `j`. -/
theorem lawOf (hS : S.Valid) (hd : Digest S) {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (h : BudgetOf p S (S.Uq (j+1))) : S.Law p.frame j := by
  subst j
  have hu : 0 ≤ S.Uq (p.past.length+1) := Uq_nonneg hS (by omega)
  constructor
  · rw [Uniform2752.DigestStep.Plan.skip_eq]
    have k := Uniform2752.DigestStep.skipped p.mark p.past
    have e : S.skipMass p.past.length = strict2752.skipMass p.past.length := by
      simp only [Sheet.skipMass, hd.acc, hd.z3]; rfl
    rw [e]; exact k
  · intro w
    refine (avg p (S.Uq (p.past.length+1)) (.fresh w)
      (fun y => y.newCost w (S.Uq (p.past.length+1))) _ ?_ (fun a => h.fresh a w)).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [Plan.frame,e,Frame.newCost]
    · have e : S.newBill w (S.Uq (p.past.length+1)) =
          (strict2752.acc * strict2752.wt (widthIndex w)) *
            (S.z w.row * S.fresh (S.Uq (p.past.length+1))) := by
        unfold Sheet.newBill
        rw [hd.acc, hd.wt, s_acc,
          s_wt]
        ring
      rw [e]
      convert mul_le_mul_of_nonneg_right (Uniform2752.DigestStep.fresh p.mark p.past w)
        (Rat.cast_nonneg.mpr (mul_nonneg (z_nonneg hS (i := w.row) (by cases w <;> decide)) (fresh_nonneg hS hu)))
        using 1
      push_cast; ring
  · refine (avg p (S.Uq (p.past.length+1)) .old
      (fun y => y.oldCost (S.Uq (p.past.length+1))) _ ?_ h.old).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [Plan.frame,e,Frame.oldCost]
    · have e : S.oldBill p.past.length (S.Uq (p.past.length+1)) =
          (strict2752.acc * (p.past.length * (6 / strict2752.z3) * (6 / strict2752.z1) / 512)) *
            (S.z 15 * S.reused (S.Uq (p.past.length+1))) := by
        unfold Sheet.oldBill
        rw [hd.acc, hd.z1, hd.z3, s_acc, s_z1,
          s_z3]
      rw [e]
      convert mul_le_mul_of_nonneg_right (Uniform2752.DigestStep.old p.mark p.past)
        (Rat.cast_nonneg.mpr (mul_nonneg (z_nonneg hS (i := 15) (by decide)) (reused_nonneg hS hu)))
        using 1
      push_cast; ring

#print axioms lawOf
end Plan

/-- **The run budget over a sheet**, for plans whose attempts meet `BudgetOf S`. -/
theorem remaining_of_plansOf (hS : S.Valid) (hd : Digest S) (plans : ℕ → ℕ → H → Plan H Ω)
    (len : ∀ n j h, (plans n j h).past.length = j)
    (budget : ∀ n j h, j < 26 → Plan.BudgetOf (plans n j h) S (S.Uq (j+1))) (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (Alt131.BUDGET_SIGN - (S.ws.getD 0 (0,0,0,1,0)).1) :=
  Sheet.remaining hS _ (fun n j h hj => Plan.lawOf (plans n j h) hS hd hj (len n j h) (budget n j h hj)) n h

#print axioms z_nonneg
#print axioms fresh_nonneg
#print axioms reused_nonneg
#print axioms remaining_of_plansOf

end
end Uniform2752.SheetParam
