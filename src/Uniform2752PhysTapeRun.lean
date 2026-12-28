import Uniform2752PhysTape
import Uniform2752PhysStages

/-!
The redesign's actual-tape budget: `PhysTape.remaining` at `physRedesign`, with the law of every
refreshed cell from the concrete selector and the paid records (`PhysStages`).

At a ready tape `x` the refreshed frame `step n j h (refresh n j h x o)` is the frame of a plan
`plans n j h x` whose kind is `PhysSelect.kind mark (hist n j h x)` at a history of length `j`, and
whose fresh and shared digests have `FreshRecord` / `SharedRecord` ((d), (f), (g), prefix facts).
`redesign_tape`: then `R·𝔼[bill] ≤ R^3349798`.
-/
set_option autoImplicit false

namespace Uniform2752.PhysTapeRun
open Uniform2754.Calls (R)
open Uniform2754.Calls.Retry (Frame)
open Uniform2752.PhysPlan (Plan)
open Uniform2752.PhysStages (FreshRecord SharedRecord)
open Uniform2752.PhysRedesign (physRedesign physRedesign_valid)
open Uniform2753.Service.Tariff.Access (bill)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section

variable {H X Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Nonempty Ω]

/-- **The redesign's actual-tape budget.** -/
theorem redesign_tape (a : Uniform2753.Service.Tariff.Access H X)
    (step : ℕ → ℕ → H → X → Frame H) (safe : a.Moves step)
    (refresh : ℕ → ℕ → H → X → BitVec 256 × Ω → X)
    (preserves : ∀ n j h, j < 26 → ∀ G : X → ℝ, (𝔼 x, 𝔼 o, G (refresh n j h x o)) = 𝔼 x, G x)
    (unlocked : ∀ n j h, j < 26 → ∀ x, a.ready (n+1) j h x → ∀ o,
      a.free (n+1) j h x (refresh n j h x o))
    (mark : Mark) (plans : ℕ → ℕ → H → X → Plan H Ω) (hist : ℕ → ℕ → H → X → History Place)
    (frame : ∀ n j h x, j < 26 → a.ready (n+1) j h x → ∀ o,
      step n j h (refresh n j h x o) = (plans n j h x).frame o)
    (kind : ∀ n j h x, (plans n j h x).kind = Uniform2752.PhysSelect.kind mark (hist n j h x))
    (len : ∀ n j h x, (hist n j h x).length = j)
    (hf : ∀ n j h x, j < 26 → a.ready (n+1) j h x → ∀ b w, (plans n j h x).kind b = .fresh w →
      FreshRecord (plans n j h x) b w (physRedesign.Uq (j+1)))
    (hs : ∀ n j h x, j < 26 → a.ready (n+1) j h x → ∀ b i w,
      (plans n j h x).kind b = .shared i w →
      SharedRecord (plans n j h x) b i w (physRedesign.Uq (j+1)))
    (n : ℕ) (h : H) (ready : ∀ x, a.ready n 0 h x) :
    R * (𝔼 x, bill step n 0 h x) ≤ R ^ (3349798:ℕ) := by
  have hP := physRedesign_valid
  have hu : ∀ j < 26, (0 : ℚ) ≤ physRedesign.Uq (j+1) := fun j hj =>
    zero_le_one.trans (hP.Uone (j+1) (by omega))
  have pay := Uniform2752.PhysTape.resample a step hP refresh preserves unlocked
    (fun n j h hj x rd => by
      have s := Uniform2752.PhysSelect.selector mark (hist n j h x) (plans n j h x) (kind n j h x)
      rw [len] at s
      have law := Uniform2752.PhysPlan.law_of_visits hP (plans n j h x) hj s
        (fun b w e => (hf n j h x hj rd b w e).visit (hu j hj))
        (fun b i w e => (hs n j h x hj rd b i w e).visit (hu j hj))
      have e : (fun o => step n j h (refresh n j h x o)) = (plans n j h x).frame :=
        funext (frame n j h x hj rd)
      rw [e]
      exact law)
  have g := Uniform2752.PhysTape.remaining a step hP safe pay n h ready
  rwa [show Alt131.BUDGET_SIGN - (physRedesign.S.ws.getD 0 (0,0,0,1,0)).1 = 3349798 from
    Uniform2752.Service.TariffRerun.Strict2752.first_row] at g

#print axioms redesign_tape

end
end Uniform2752.PhysTapeRun
