import Uniform2752StrictBudget
import Uniform2752OwnerStage

/-!
`Uniform2752StrictBudget` with the completion pass counted as work
(docs/reduction/FSOwnerCount2752.md, section 5). A fresh attempt is any per-table stage whose
physical calls `B t` are at most `overhead w + W t`, with the extended work `W t` within the failure
cap, its moment at most `Sr 0 * R^fee w` and the failure probability at most `rate 0`; an old
attempt is an `OwnerRun` per table followed by `afterOld u`. No FS reserve is assumed.

* `Plan.StartExt`, `Plan.RepeatExt`: the two attempt forms.
* `Plan.start_le_ext`, `Plan.repeat_le_ext`: the cost bounds of `Plan.Budget`.
* `Plan.assemble_ext`: they give `strict2752.Law p.frame j`.
* `remaining_ext`: the strict run leaves `R^3349798` of the signing budget.

`OwnerGateExt.SRequest.charge_ext` is the fresh stage over the tapes in this form; the per-table
image supplier is the remaining part.
-/
set_option autoImplicit false

namespace Uniform2752.StrictBudgetExt
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Wire (Table)
open Uniform2752.DigestStep (Plan mode)
open Uniform2752.StrictCalls (S row fee overhead upper afterOld reused_eq)
open Uniform2752.StrictBudget.Plan (perTable afterOld_nonneg)
open Uniform2752.OwnerStage (OwnerRun owner_fresh owner_repeat)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
set_option maxHeartbeats 800000

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

namespace Plan
variable (p : Plan H (Table × Ω))

/-- A fresh attempt: per table, a stage with physical calls `B t`, extended work `W t` and
failure flag `f t`. -/
def StartExt (a : BitVec 256) (w : Width) (u : ℚ) :=
  ∃ (B W : Table → ℕ) (f : Table → Bool) (s : ℝ),
    (∀ t, B t ≤ overhead w + W t) ∧ (∀ t, overhead w + W t ≤ row w.row + row 8) ∧
    (𝔼 t, R ^ W t) ≤ (S.Sr 0 : ℝ) * R ^ fee w ∧
    (𝔼 t, if f t then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ) ∧
    0 ≤ s ∧ s ≤ (upper u : ℝ) ∧
    ∀ t, perTable p a u t ≤ if f t then R ^ (B t + Alt131.sibC 0) * u else R ^ B t * s

/-- An old attempt: an owner run per table, then `afterOld u`. -/
def RepeatExt (a : BitVec 256) (u : ℚ) :=
  ∃ (w : Width) (run : Table → OwnerRun w),
    ∀ t, perTable p a u t ≤ R ^ (run t).physical * (afterOld u : ℝ)

omit [Nonempty Ω] in
theorem start_le_ext {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u) (b : StartExt p a w u) :
    p.cost u a ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  obtain ⟨B,W,f,s,hp,hc,hm,hf,hs,hsu,h⟩ := b
  rw [Plan.cost,ex_prod]
  exact (ex_le_ex (fun t => h t)).trans (owner_fresh B W f w hp hc hm hf hs hsu hu)

omit [Nonempty Ω] in
theorem repeat_le_ext {a : BitVec 256} {u : ℚ} (hu : 0 ≤ afterOld u) (b : RepeatExt p a u) :
    p.cost u a ≤ ((S.z 15 * S.reused u : ℚ) : ℝ) := by
  obtain ⟨w,run,h⟩ := b
  rw [Plan.cost,ex_prod]
  refine ex_le_const fun t => (h t).trans ?_
  have g := mul_le_mul_of_nonneg_right (owner_repeat (run t)) (Rat.cast_nonneg.mpr hu)
  rw [reused_eq,←mul_assoc,Rat.cast_mul,Rat.cast_mul]
  exact g

theorem assemble_ext {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (hf : ∀ a w, mode p.mark p.past a = .fresh w → StartExt p a w (strict2752.Uq (j+1)))
    (ho : ∀ a, mode p.mark p.past a = .old → RepeatExt p a (strict2752.Uq (j+1))) :
    strict2752.Law p.frame j := by
  have hu : 0 ≤ strict2752.Uq (j+1) :=
    zero_le_one.trans (Uniform2752.StrictCalls.valid.2.1 _ (by omega))
  exact p.law hj len ⟨fun a w e => start_le_ext p hu (hf a w e),
    fun a e => repeat_le_ext p (afterOld_nonneg j hj) (ho a e)⟩

#print axioms start_le_ext
#print axioms repeat_le_ext
#print axioms assemble_ext
end Plan

/-- **The strict run leaves `R^3349798`**, for plans whose fresh attempts are owner stages with
the completion pass as work and whose old attempts are owner runs, with no FS reserve. -/
theorem remaining_ext (plans : ℕ → ℕ → H → Plan H (Table × Ω))
    (len : ∀ n j h, (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      Plan.StartExt (plans n j h) a w (strict2752.Uq (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      Plan.RepeatExt (plans n j h) a (strict2752.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (3349798:ℕ) :=
  Uniform2752.Service.TariffRerun.Strict2752.remaining _
    (fun n j h hj => Plan.assemble_ext (plans n j h) hj (len n j h) (hf n j h hj) (ho n j h hj)) n h

#print axioms remaining_ext

end
end Uniform2752.StrictBudgetExt
