import Uniform2752OwnerGateExt
import Uniform2752StrictBudgetExt

/-!
The open input of the 2,752 owner budget (docs/reduction/FSOwnerCount2752.md, section 7) as a
structure, and its reduction to the strict stage bound. A `Coupling r w Ω` couples the physical owner
runs `run a` (with the completion pass as work) to a uniform expanded tape `tape a`; off the flawed
tapes the extended work is at most `needed` on the projected tape, and a failed run fails on the
tape (`fails`, the strict request's modeled failure).

* `Coupling.moment`: `E R^work ≤ Sr 0 * R^fee w` (through `transfer_ext` at the bad-tape exponent
  `847545`).
* `Coupling.failure`: the probability of a failed run is at most `rate 0`.
* `Coupling.charge`: the stage over the physical calls is at most `z w.row * fresh u`.
* `StartCoupled`, `start_le_coupled`: a fresh plan attempt whose payment at every outcome (table and
  oracle) is the stage of a coupled run costs at most `z w.row * fresh u`.
* `assemble_coupled`, `remaining_coupled`: with `RepeatExt` old attempts, `strict2752.Law` and
  `R * run ≤ R^3349798`.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerCoupling
open ShrincsGolfCandidate.Match Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd share_merkle)
open Uniform2754.Calls (R rate_one Width Fresh flawed needed fails expanded_loss balanced prob)
open Uniform2752.StrictCalls (S fee upper overhead)
open Uniform2752.StrictGate (SRequest)
open Uniform2752.OwnerStage (OwnerRun owner_fresh work_max)
open Uniform2752.OwnerGateExt (transfer_ext ownerPriceExt)
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

/-- **The open input**: physical owner runs coupled to a uniform expanded tape. -/
structure Coupling (r : SRequest) (w : Width) (Ω : Type) [Fintype Ω] where
  tape : Ω → Fresh w
  uniform : ∀ g : Fresh w → ℝ, (𝔼 a, g (tape a)) = 𝔼 p, g p
  run : Ω → OwnerRun w
  failed : Ω → Bool
  good : ∀ a, ¬ flawed merkleNodeOf rsd (tape a) →
    (run a).work ≤ needed merkleNodeOf rsd r.good (tape a).1
  fail_le : ∀ a, failed a = true → fails merkleNodeOf rsd r.good r.anyOffer (tape a) = true

variable {r : SRequest} {w : Width} {Ω : Type} [Fintype Ω] (c : Coupling r w Ω)

theorem Coupling.moment : (𝔼 a, R ^ (c.run a).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w := by
  refine transfer_ext merkleNodeOf rsd r.good balanced r.mean (ownerPriceExt w)
    (fun a => (c.run a).work) (fun a => (c.tape a).1)
    (fun a => decide (flawed merkleNodeOf rsd (c.tape a)))
    (fun g => (c.uniform (fun p => g p.1)).trans (ex_fst g)) ?_ ?_ ?_
  · intro a h
    have nf : ¬ flawed merkleNodeOf rsd (c.tape a) := of_decide_eq_false h
    exact ⟨by by_contra bad; exact nf (.inl bad), c.good a nf⟩
  · intro a
    have := (c.run a).work_le
    have := work_max w
    omega
  · rw [c.uniform (fun p => if decide (flawed merkleNodeOf rsd p) then (1 : ℝ) else 0)]
    simpa only [prob,pr,decide_eq_true_eq] using
      expanded_loss merkleNodeOf share_merkle rsd balanced w

theorem Coupling.failure :
    (𝔼 a, if c.failed a then (1 : ℝ) else 0) ≤ (S.rate 0 : ℝ) := by
  refine le_trans ?_ (r.failure w)
  have e := c.uniform (fun p => if fails merkleNodeOf rsd r.good r.anyOffer p then (1 : ℝ) else 0)
  unfold prob
  rw [← e]
  refine Finset.expect_le_expect fun a _ => ?_
  cases h : c.failed a
  · simp only [Bool.false_eq_true, if_false]
    split <;> norm_num
  · simp [c.fail_le a h]

/-- **The coupled stage**: at most `z w.row * fresh u`. -/
theorem Coupling.charge {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hsu : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 a, if c.failed a then R ^ ((c.run a).physical + Alt131.sibC 0) * u
      else R ^ (c.run a).physical * s) ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) :=
  owner_fresh (fun a => (c.run a).physical) (fun a => (c.run a).work) c.failed w
    (fun a => (c.run a).padded) (fun a => (c.run a).fail_cap) c.moment c.failure hs hsu hu

section plan
open Uniform2754.Calls.Wire (Table)
open Uniform2752.DigestStep (Plan mode)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Uniform2752.StrictBudget.Plan (afterOld_nonneg)
open Uniform2752.StrictBudgetExt.Plan (RepeatExt repeat_le_ext)
variable {H Ω' : Type} [Fintype Ω'] [Nonempty Ω'] (p : Plan H (Table × Ω'))

/-- A fresh attempt whose payment at every outcome is the stage of a coupled owner run. -/
def StartCoupled (a : BitVec 256) (w : Width) (u : ℚ) : Prop :=
  ∃ (r : SRequest) (c : Coupling r w (Table × Ω')) (s : ℝ), 0 ≤ s ∧ s ≤ (upper u : ℝ) ∧
    ∀ x, (p.play a x).pay (fun _ => u) ≤
      if c.failed x then R ^ ((c.run x).physical + Alt131.sibC 0) * u else R ^ (c.run x).physical * s

omit [Nonempty Ω'] in
theorem start_le_coupled {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u)
    (b : StartCoupled p a w u) : p.cost u a ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  obtain ⟨r,c,s,hs,hsu,h⟩ := b
  exact (Finset.expect_le_expect fun x _ => h x).trans (c.charge hs hsu hu)

theorem assemble_coupled {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (hf : ∀ a w, mode p.mark p.past a = .fresh w → StartCoupled p a w (strict2752.Uq (j+1)))
    (ho : ∀ a, mode p.mark p.past a = .old → RepeatExt p a (strict2752.Uq (j+1))) :
    strict2752.Law p.frame j := by
  have hu : 0 ≤ strict2752.Uq (j+1) :=
    zero_le_one.trans (Uniform2752.StrictCalls.valid.2.1 _ (by omega))
  exact p.law hj len ⟨fun a w e => start_le_coupled p hu (hf a w e),
    fun a e => repeat_le_ext p (afterOld_nonneg j hj) (ho a e)⟩

/-- **The strict run leaves `R^3349798`**, for plans whose fresh attempts are coupled owner runs
and whose old attempts are owner runs. -/
theorem remaining_coupled (plans : ℕ → ℕ → H → Plan H (Table × Ω'))
    (len : ∀ n j h, (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      StartCoupled (plans n j h) a w (strict2752.Uq (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      RepeatExt (plans n j h) a (strict2752.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (3349798:ℕ) :=
  Uniform2752.Service.TariffRerun.Strict2752.remaining _
    (fun n j h hj => assemble_coupled (plans n j h) hj (len n j h) (hf n j h hj) (ho n j h hj)) n h
end plan

#print axioms Coupling.moment
#print axioms Coupling.failure
#print axioms Coupling.charge
#print axioms start_le_coupled
#print axioms assemble_coupled
#print axioms remaining_coupled

end
end Uniform2752.OwnerCoupling
