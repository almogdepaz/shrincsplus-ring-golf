import Uniform2752StrictCalls

/-!
The owner-visit stage at the 2,752 strict row with the completion pass counted
(docs/reduction/FSOwnerCount2752.md, section 5). The signer's second-list appends make up to
`secondCap w` further internal calls on one visit. They are charged as work, not to the FS reserve:
an `OwnerRun` is a visit `v` (the 2,754 trace), the second-pass count `second`, and the physical
call count, with `physical ≤ v.calls + second`. Its extended work is `v.work + second`.

* `OwnerRun.within`: the reserve calls are `0`.
* `OwnerRun.padded`: `physical ≤ overhead w + work`.
* `caps`, `OwnerRun.fail_cap`, `OwnerRun.repeat_cap`: `overhead w + work` fits rows `w.row + 8` and
  rows `15 + 8` of `strict2752` (slacks `18403, 12923, 2343` and `96655, 73864, 39105`).
* `owner_stage`: the stage bound for any physical count `B` and extended work `W` with those caps,
  given the work moment and the failure probability.
* `owner_fresh`: with the remaining stages `s ≤ upper u`, at most `z w.row * fresh u`.
* `owner_repeat`: `R^physical ≤ z 15 * zC 0`.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerStage
open Alt131 (sibC)
open Uniform2754.Calls (R rate_one Width Visit fixed search cost)
open Uniform2752.Service.TariffRerun (Sheet)
open Uniform2752.StrictCalls (S row row_bound z_nonneg Sr_nonneg reserve fee overhead links upper
  fresh_eq)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 400000

/-- The most second-list appends one visit makes (FSOwnerCount2752, section 2). -/
def secondCap : Width → ℕ
  | .w16 => 38074
  | .w32 => 40666
  | .w64 => 43130

/-- One owner visit with its completion pass. -/
structure OwnerRun (w : Width) where
  v : Visit w
  second : ℕ
  bounded : second ≤ secondCap w
  physical : ℕ
  accounted : physical ≤ v.calls + second

variable {w : Width}

def OwnerRun.work (t : OwnerRun w) := t.v.work + t.second
def OwnerRun.extra (t : OwnerRun w) := t.physical - (t.v.calls + t.second)

theorem OwnerRun.within (t : OwnerRun w) : t.extra ≤ reserve := by
  unfold OwnerRun.extra
  rw [Nat.sub_eq_zero_of_le t.accounted]
  exact Nat.zero_le _

theorem OwnerRun.padded (t : OwnerRun w) : t.physical ≤ overhead w + t.work := by
  have := t.v.calls_le
  have := t.accounted
  unfold overhead OwnerRun.work
  omega

theorem caps (w : Width) :
    overhead w + (cost (search w) + 722181) + secondCap w ≤ row w.row + row 8 ∧
    overhead w + (cost (search w) + 722181) + secondCap w ≤ row 15 + row 8 := by
  cases w <;> decide +kernel

theorem OwnerRun.work_le (t : OwnerRun w) :
    t.work ≤ cost (search w) + 722181 + secondCap w := by
  have := t.v.work_le
  have := t.bounded
  unfold OwnerRun.work
  omega

theorem OwnerRun.fail_cap (t : OwnerRun w) : overhead w + t.work ≤ row w.row + row 8 := by
  have := t.work_le
  have := (caps w).1
  omega

theorem OwnerRun.repeat_cap (t : OwnerRun w) : overhead w + t.work ≤ row 15 + row 8 := by
  have := t.work_le
  have := (caps w).2
  omega

/-- The largest extended work, at width 64. -/
theorem work_max (w : Width) : cost (search w) + 722181 + secondCap w ≤ 847545 := by
  cases w <;> decide +kernel

theorem owner_stage {Ω : Type} [Fintype Ω] (B W : Ω → ℕ) (f : Ω → Bool) (w₀ : Width)
    {s u : ℝ}
    (hp : ∀ a, B a ≤ overhead w₀ + W a)
    (hc : ∀ a, overhead w₀ + W a ≤ row w₀.row + row 8)
    (hm : (𝔼 a, R ^ W a) ≤ (S.Sr 0 : ℝ) * R ^ fee w₀)
    (hf : (𝔼 a, if f a then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ))
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (𝔼 a, if f a then R ^ (B a + sibC 0) * u else R ^ B a * s) ≤
      (S.z w₀.row : ℝ) * ((S.Sr 0 : ℝ) * s + (S.f 0 : ℝ) * u) := by
  obtain ⟨e,_,_,k,hi⟩ := links w₀
  have r : 0 ≤ R := zero_le_one.trans rate_one
  let M := row w₀.row + row 8 + row 12
  have hard_le : R ^ M ≤ (S.z w₀.row : ℝ) * (S.zC 0 : ℝ) * (S.sib 0 : ℝ) := by
    unfold M
    rw [pow_add,pow_add]
    have zw := row_bound w₀.row hi
    have t := mul_le_mul zw (row_bound 8 (by decide)) (pow_nonneg r _) ((pow_nonneg r _).trans zw)
    exact mul_le_mul t (row_bound 12 (by decide)) (pow_nonneg r _)
      ((mul_nonneg (pow_nonneg r _) (pow_nonneg r _)).trans t)
  have pf : 0 ≤ (S.rate 0 : ℝ) := by
    refine le_trans ?_ hf
    exact Finset.expect_nonneg fun a _ => by split <;> simp
  have loss := (mul_le_mul_of_nonneg_left hf (pow_nonneg r M)).trans
    (mul_le_mul_of_nonneg_right hard_le pf)
  have gain : (𝔼 a, R ^ (overhead w₀ + W a)) ≤ (S.Sr 0 : ℝ) * (S.z w₀.row : ℝ) := by
    calc
      _ = R ^ overhead w₀ * (𝔼 a, R ^ W a) := by simp only [pow_add, mul_expect]
      _ ≤ R ^ overhead w₀ * ((S.Sr 0 : ℝ) * R ^ fee w₀) :=
        mul_le_mul_of_nonneg_left hm (pow_nonneg r _)
      _ ≤ _ := by
        rw [mul_left_comm,←pow_add,e]
        exact mul_le_mul_of_nonneg_left (row_bound _ hi) (Sr_nonneg 0)
  refine le_trans ?_ (show _ ≤ (S.z w₀.row : ℝ) * ((S.Sr 0 : ℝ) * s + (S.f 0 : ℝ) * u) from
    (add_le_add (mul_le_mul_of_nonneg_right gain hs) (mul_le_mul_of_nonneg_right loss hu)).trans
      (le_of_eq (by unfold Sheet.f; push_cast; ring)))
  rw [mul_expect,expect_mul,expect_mul,←expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : f a
  · simp only [h,if_true,mul_one]
    have t : B a + sibC 0 ≤ M := by
      unfold M
      have := hp a
      have := hc a
      omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one t) hu).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg r _) hs))
  · simp only [h,Bool.false_eq_true,if_false,mul_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one (hp a)) hs

theorem owner_fresh {Ω : Type} [Fintype Ω] (B W : Ω → ℕ) (f : Ω → Bool) (w₀ : Width)
    {s : ℝ} {u : ℚ}
    (hp : ∀ a, B a ≤ overhead w₀ + W a)
    (hc : ∀ a, overhead w₀ + W a ≤ row w₀.row + row 8)
    (hm : (𝔼 a, R ^ W a) ≤ (S.Sr 0 : ℝ) * R ^ fee w₀)
    (hf : (𝔼 a, if f a then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ))
    (hs : 0 ≤ s) (hsu : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 a, if f a then R ^ (B a + sibC 0) * u else R ^ B a * s) ≤
      ((S.z w₀.row * S.fresh u : ℚ) : ℝ) := by
  have hi : w₀.row < 16 := (links w₀).2.2.2.2
  refine (owner_stage B W f w₀ hp hc hm hf hs (by exact_mod_cast hu : 0 ≤ (u : ℝ))).trans ?_
  rw [fresh_eq]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hsu (Sr_nonneg 0)) le_rfl) (z_nonneg _ hi)

theorem owner_repeat (t : OwnerRun w) : R ^ t.physical ≤ (S.z 15 : ℝ) * (S.zC 0 : ℝ) := by
  have p : t.physical ≤ row 15 + row 8 := t.padded.trans t.repeat_cap
  refine (pow_le_pow_right₀ rate_one p).trans ?_
  rw [pow_add]
  have r := zero_le_one.trans rate_one
  exact mul_le_mul (row_bound 15 (by decide)) (row_bound 8 (by decide))
    (pow_nonneg r _) ((pow_nonneg r _).trans (row_bound 15 (by decide)))

#print axioms OwnerRun.within
#print axioms caps
#print axioms owner_stage
#print axioms owner_fresh
#print axioms owner_repeat

end
end Uniform2752.OwnerStage
