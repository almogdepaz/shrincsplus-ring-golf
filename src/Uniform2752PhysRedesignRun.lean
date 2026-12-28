import Uniform2752PhysPlan
import Uniform2752PhysRedesign

/-!
**The redesign's signing budget from its interfaces.** For plans at every level whose digests
meet the selector interface (`PhysPlan.Selector`) and whose paid visits meet the stage interfaces
(`PhysPlan.FreshVisit`, `PhysPlan.SharedVisit`) at the redesign sheet `physRedesign`, the run
leaves `R^3349798` of the signing budget.
-/
set_option autoImplicit false

namespace Uniform2752.PhysRedesignRun
open Uniform2752.PhysPlan (Plan Selector FreshVisit SharedVisit remaining_of_visits)
open Uniform2752.PhysRedesign (physRedesign physRedesign_valid)
open Uniform2752.Service.TariffRerun.Strict2752 (first_row)
open Uniform2754.Calls (R Width)
open Uniform2754.Calls.Retry (run)
noncomputable section

theorem redesign_remaining {H Ω : Type} [Fintype Ω] [Nonempty Ω] (plans : ℕ → ℕ → H → Plan H Ω)
    (sel : ∀ n j h, j < 26 → Selector physRedesign (plans n j h) j)
    (hf : ∀ n j h, j < 26 → ∀ a w, (plans n j h).kind a = .fresh w →
      FreshVisit physRedesign (plans n j h) a w (physRedesign.Uq (j+1)))
    (hs : ∀ n j h, j < 26 → ∀ a i w, (plans n j h).kind a = .shared i w →
      SharedVisit physRedesign (plans n j h) a i w (physRedesign.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * run (fun n j h => (plans n j h).frame) n 0 h ≤ R ^ (3349798:ℕ) := by
  have g := remaining_of_visits physRedesign_valid plans sel hf hs n h
  rwa [show Alt131.BUDGET_SIGN - (physRedesign.S.ws.getD 0 (0,0,0,1,0)).1 = 3349798 from
    first_row] at g

#print axioms redesign_remaining

end
end Uniform2752.PhysRedesignRun
