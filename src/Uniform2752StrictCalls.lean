import Uniform2752StrictSheet
import Uniform2754Calls

/-!
The owner-visit charges of `Uniform2754Calls` (`links`, `Visit.repeat_le`, `success_le`, `stage_le`)
at the 2,752 strict sheet `strict2752` (`Uniform2752StrictSheet`), with the FS reserve 96 of its
rows. The visit, its traces (`fixed`, `search`) and `stage` are the 2,754 ones: the FS build and the
search costs are the same at 2,752. Only the rows, the offer `Sr 0`, the owner fees and the failure
rate change.

* `links`: the rows of `strict2752` against the visit costs: `overhead w + fee w = row w.row`
  (`overhead = cost (fixed w) + 96 + 1`), the repeat row 15, the offer row 8, `sibC 0 = row 12`.
* `Visit.repeat_le`: a visit with at most `96` extra calls costs at most `z 15 * zC 0`.
* `stage_le`: given the owner work moment `𝔼 R^work ≤ Sr 0 * R^fee w` and the failure probability
  `≤ rate 0` of the sheet, the visit stage is at most `z w.row * (Sr 0 * s + f 0 * u)`.
* `fresh_charge`: with `s ≤ upper u`, that is at most `z w.row * fresh u` (`Plan.Budget.fresh`).
* `reused_eq`: `reused u = zC 0 * afterOld u`, the form `Plan.Budget.old` takes.

Hypotheses left to the callers: `extra ≤ reserve` (the FS reserve, 96), the work moment (the owner
fees `31132, 34612, 45472` at `Sr 0 = 1.1921100467`) and the failure probability.
-/
set_option autoImplicit false

namespace Uniform2752.StrictCalls
open Alt131 (sibC)
open Uniform2754.Calls (R rate_one Width Visit fixed search cost stage)
open Uniform2752.Service.TariffRerun (Sheet)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752 strict2752_check)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 400000

abbrev S := strict2752

theorem valid : S.Valid := Sheet.check_sound _ strict2752_check

/-- The exponent of row `i` of the strict sheet. -/
def row (i : ℕ) : ℕ := (S.ws.getD i (0,0,0,1,0)).1

theorem row_bound (i : ℕ) (hi : i < 16) : R ^ row i ≤ (S.z i : ℝ) := Sheet.row_bound valid i hi

theorem z_nonneg (i : ℕ) (hi : i < 16) : 0 ≤ (S.z i : ℝ) :=
  (pow_nonneg (zero_le_one.trans rate_one) _).trans (row_bound i hi)

theorem Sr_nonneg (l : ℕ) : 0 ≤ (S.Sr l : ℝ) := by
  unfold Sheet.Sr; push_cast; positivity

/-- The FS reserve of the strict rows: the extra calls a visit may make. -/
def reserve : ℕ := 96

/-- The owner fees: `Uniform2752.PriceTables.feeU4/5/6`. -/
def fee : Width → ℕ
  | .w16 => 31132 | .w32 => 34612 | .w64 => 45472

def overhead (w : Width) := cost (fixed w) + reserve + 1

theorem links (w : Width) :
    overhead w + fee w = row w.row ∧
    overhead w + cost (search w) ≤ row 15 ∧
    cost (search w) + 722181 ≤ row 8 ∧
    sibC 0 = row 12 ∧ w.row < 16 := by
  cases w <;> decide +kernel

variable {w : Width}

theorem Visit.padded (v : Visit w) {extra : ℕ} (h : extra ≤ reserve) :
    v.calls + extra ≤ overhead w + v.work := by
  have := v.calls_le
  unfold overhead
  omega

theorem Visit.repeat_le (v : Visit w) {extra : ℕ} (h : extra ≤ reserve) :
    R ^ (v.calls + extra) ≤ (S.z 15 : ℝ) * (S.zC 0 : ℝ) := by
  obtain ⟨_,a,b,_⟩ := links w
  have c := v.work_le
  have d := Visit.padded v h
  have p : v.calls + extra ≤ row 15 + row 8 := by omega
  refine (pow_le_pow_right₀ rate_one p).trans ?_
  rw [pow_add]
  have r := zero_le_one.trans rate_one
  exact mul_le_mul (row_bound 15 (by decide)) (row_bound 8 (by decide))
    (pow_nonneg r _) ((pow_nonneg r _).trans (row_bound 15 (by decide)))

variable {Ω : Type} [Fintype Ω] (visit : Ω → Visit w) (extra : Ω → ℕ)
    (failed : Ω → Bool)

theorem success_le (he : ∀ a, extra a ≤ reserve)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w) :
    (𝔼 a, R ^ ((visit a).calls + extra a)) ≤ (S.Sr 0 : ℝ) * (S.z w.row : ℝ) := by
  obtain ⟨e,_,_,_,hi⟩ := links w
  have p : 0 ≤ R := zero_le_one.trans rate_one
  calc
    _ ≤ 𝔼 a, R ^ (overhead w + (visit a).work) := by
      exact Finset.expect_le_expect fun a _ =>
        pow_le_pow_right₀ rate_one (Visit.padded (visit a) (he a))
    _ = R ^ overhead w * (𝔼 a, R ^ (visit a).work) := by simp only [pow_add, mul_expect]
    _ ≤ R ^ overhead w * ((S.Sr 0 : ℝ) * R ^ fee w) :=
      mul_le_mul_of_nonneg_left hm (pow_nonneg p _)
    _ ≤ _ := by
      rw [mul_left_comm,←pow_add,e]
      exact mul_le_mul_of_nonneg_left (row_bound _ hi) (Sr_nonneg 0)

theorem stage_le (he : ∀ a, extra a ≤ reserve)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w)
    (hf : (𝔼 a, if failed a then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ))
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    stage visit extra failed s u ≤ (S.z w.row : ℝ) * ((S.Sr 0 : ℝ) * s + (S.f 0 : ℝ) * u) := by
  obtain ⟨e,_,b,k,hi⟩ := links w
  have r : 0 ≤ R := zero_le_one.trans rate_one
  let M := row w.row + row 8 + row 12
  have hard_le : R ^ M ≤ (S.z w.row : ℝ) * (S.zC 0 : ℝ) * (S.sib 0 : ℝ) := by
    unfold M
    rw [pow_add,pow_add]
    have zw := row_bound w.row hi
    have t := mul_le_mul zw (row_bound 8 (by decide)) (pow_nonneg r _) ((pow_nonneg r _).trans zw)
    exact mul_le_mul t (row_bound 12 (by decide)) (pow_nonneg r _)
      ((mul_nonneg (pow_nonneg r _) (pow_nonneg r _)).trans t)
  have pf : 0 ≤ (S.rate 0 : ℝ) := by
    refine le_trans ?_ hf
    exact Finset.expect_nonneg fun a _ => by split <;> simp
  have loss := (mul_le_mul_of_nonneg_left hf (pow_nonneg r M)).trans
    (mul_le_mul_of_nonneg_right hard_le pf)
  have gain := success_le visit extra he hm
  refine le_trans ?_ (show _ ≤ (S.z w.row : ℝ) * ((S.Sr 0 : ℝ) * s + (S.f 0 : ℝ) * u) from
    (add_le_add (mul_le_mul_of_nonneg_right gain hs) (mul_le_mul_of_nonneg_right loss hu)).trans
      (le_of_eq (by unfold Sheet.f; push_cast; ring)))
  rw [Uniform2754.Calls.stage,mul_expect,expect_mul,expect_mul,←expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : failed a
  · simp only [h,if_true,mul_one]
    have ha := Visit.padded (visit a) (he a)
    have hw := (visit a).work_le
    have t : (visit a).calls + extra a + sibC 0 ≤ M := by unfold M; omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one t) hu).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg r _) hs))
  · simp [h]

/-- The fresh stages above the owner visit (`Uniform2754.Calls.upperStages` on the sheet). -/
def upper (u : ℚ) : ℚ :=
  S.Sr 1 * S.zT 0 * (S.Sr 2 * S.zT 1 * (S.Sr 3 * S.zT 2 * S.zT 3 + S.f 3 * u) + S.f 2 * u) +
    S.f 1 * u

theorem fresh_eq (u : ℚ) : S.fresh u = S.Sr 0 * upper u + S.f 0 * u := by
  unfold Sheet.fresh upper; ring

theorem fresh_charge (he : ∀ a, extra a ≤ reserve)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w)
    (hf : (𝔼 a, if failed a then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ))
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    stage visit extra failed s u ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  have hi : w.row < 16 := (links w).2.2.2.2
  refine (stage_le visit extra failed he hm hf hs (by exact_mod_cast hu : 0 ≤ (u : ℝ))).trans ?_
  rw [fresh_eq]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hc (Sr_nonneg 0)) le_rfl) (z_nonneg _ hi)

/-- What an old (repeated) attempt pays after its visit (`Uniform2754.Calls.Digest.afterOld`). -/
def afterOld (u : ℚ) : ℚ :=
  S.zC 1 * (S.Sr 2 * S.zT 1 * (S.Sr 3 * S.zT 2 * S.zT 3 + S.f 3 * u) + S.f 2 * u + S.sib 1 * u) +
    S.sib 0 * u

theorem reused_eq (u : ℚ) : S.reused u = S.zC 0 * afterOld u := by
  unfold Sheet.reused afterOld; ring

#print axioms links
#print axioms Visit.repeat_le
#print axioms stage_le
#print axioms fresh_charge
#print axioms reused_eq

end
end Uniform2752.StrictCalls
