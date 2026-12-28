import Uniform2752OwnerWire
import Uniform2752StrictBudgetExt

/-!
The strict run budget for plans whose fresh attempts are strict stateful image visits with their
completion pass (`Uniform2752OwnerWire.stateRun`) and whose old attempts are owner runs
(`Uniform2752StrictBudgetExt.Plan.RepeatExt`). No FS reserve is assumed.

* `Plan.StartRun`, `Plan.start_le_run`: the fresh attempt form and its `Plan.Budget` bound.
* `Plan.assemble_run`: `strict2752.Law p.frame j`.
* `remaining_run`: the strict run leaves `R^3349798` of the signing budget.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerWirePlan
open ShrincsGolfCandidate.Match Finset BigOperators
open Uniform2754.Calls (R Width)
open Uniform2754.Calls.Wire (Table Place Bases Unread packets exception)
open Uniform2752Req.Calls.Wire (Opening.stateAt)
open Uniform2752.StrictCalls (S upper)
open Uniform2752.StrictWire (SReq)
open Uniform2752.OwnerStage (OwnerRun)
open Uniform2752.OwnerWire (paymentRun stateRun)
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

open Uniform2752.DigestStep (Plan mode)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Uniform2752.StrictBudget.Plan (perTable afterOld_nonneg)
open Uniform2752.StrictBudgetExt.Plan (RepeatExt repeat_le_ext)
variable {H Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Plan H (Table × Ω))

/-- A fresh attempt: the strict stateful image visit at a place `q`, as an owner run with an
empty completion pass off the exception draws. -/
def Plan.StartRun (a : BitVec 256) (w : Width) (u : ℚ) : Prop :=
  ∃ (q : Place) (x : Table → Bases) (r : Table → SReq) (run : Table → OwnerRun w) (s : ℝ),
    Unread w q x ∧ Unread w q r ∧ (∀ t, (run t).v = (Opening.stateAt w q x r t).1) ∧
    (∀ h, ¬ exception w q (x (packets h)) h → (run (packets h)).second = 0) ∧
    0 ≤ s ∧ s ≤ (upper u : ℝ) ∧
    ∀ t, perTable p a u t ≤ paymentRun (run t) (Opening.stateAt w q x r t).2 s u

omit [Nonempty Ω] in
theorem Plan.start_le_run {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u)
    (b : Plan.StartRun p a w u) : p.cost u a ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  obtain ⟨q,x,r,run,s,hx,hr,hv,hsec,hs,hc,h⟩ := b
  rw [Plan.cost,ex_prod]
  exact (ex_le_ex (fun t => h t)).trans (stateRun w q x r hx hr run hv hsec hs hc hu)

theorem Plan.assemble_run {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (hf : ∀ a w, mode p.mark p.past a = .fresh w → Plan.StartRun p a w (strict2752.Uq (j+1)))
    (ho : ∀ a, mode p.mark p.past a = .old → RepeatExt p a (strict2752.Uq (j+1))) :
    strict2752.Law p.frame j := by
  have hu : 0 ≤ strict2752.Uq (j+1) :=
    zero_le_one.trans (Uniform2752.StrictCalls.valid.2.1 _ (by omega))
  exact p.law hj len ⟨fun a w e => Plan.start_le_run p hu (hf a w e),
    fun a e => repeat_le_ext p (afterOld_nonneg j hj) (ho a e)⟩

/-- **The strict run leaves `R^3349798`**, for plans whose fresh attempts are strict image visits
with their completion pass and whose old attempts are owner runs. -/
theorem remaining_run (plans : ℕ → ℕ → H → Plan H (Table × Ω))
    (len : ∀ n j h, (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      Plan.StartRun (plans n j h) a w (strict2752.Uq (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      RepeatExt (plans n j h) a (strict2752.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (3349798:ℕ) :=
  Uniform2752.Service.TariffRerun.Strict2752.remaining _
    (fun n j h hj => Plan.assemble_run (plans n j h) hj (len n j h) (hf n j h hj) (ho n j h hj)) n h

#print axioms Plan.start_le_run
#print axioms Plan.assemble_run
#print axioms remaining_run

end
end Uniform2752.OwnerWirePlan
