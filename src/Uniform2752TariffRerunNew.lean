import Uniform2752TariffRerun
import Uniform2754ChainServiceNewRerun

/-!
Statement and proofs; built by the lead before landing.

The test instance of `Uniform2752TariffRerun`: the NewTariff sheet (`Uniform2754ChainServiceNewTariff`)
as a `Sheet`. It passes the Boolean check (`newSheet_check`, by `decide +kernel`). Its definitions
are the NewTariff ones (`step_eq`, `Uq_eq`, `z_eq`, by `rfl`), its `Law` is NewRerun's `Tariff.Law`
(`law_iff`), and the parametric `remaining` gives NewRerun's `remaining` (`remaining_new`).
-/
set_option autoImplicit false

namespace Uniform2752.Service.TariffRerun.New
open Alt131 (BUDGET_SIGN ZR Z1 Z3 B)
open Uniform2754.Calls (R)
open Uniform2754.Calls.Retry (Frame run)
open Uniform2753.Bridge (newSR newQ)
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 500000

/-- The NewTariff sheet. -/
def newSheet : Sheet where
  ws := Uniform2753.Service.Tariff.ws
  U := Uniform2753.Service.Tariff.U
  sr := newSR
  q := newQ
  bits := B
  acc := Uniform2754.Signing.acceptance
  wt := Uniform2754.Signing.wt
  z1 := Z1
  z3 := Z3
  zr := ZR

/-- **The NewTariff sheet passes the check.** -/
theorem newSheet_check : newSheet.check = true := by decide +kernel

theorem z_eq : newSheet.z = Uniform2753.Service.Tariff.z := rfl
theorem Uq_eq : newSheet.Uq = Uniform2753.Service.Tariff.Uq := rfl
theorem step_eq : newSheet.step = Uniform2753.Service.Tariff.step := rfl

theorem law_iff {H Ω : Type} [Fintype Ω] (draw : Ω → Frame H) (j : ℕ) :
    newSheet.Law draw j ↔ Uniform2753.Service.Tariff.Law draw j :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- NewRerun's `remaining`, from the parametric theorem. -/
theorem remaining_new {H Ω : Type} [Fintype Ω] (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → Uniform2753.Service.Tariff.Law (draw n j h) j)
    (n : ℕ) (h : H) : R * run draw n 0 h ≤ R ^ (3349785:ℕ) := by
  have r := Sheet.remaining (Sheet.check_sound _ newSheet_check) draw
    (fun n j h hj => (law_iff _ _).2 (law n j h hj)) n h
  have e : BUDGET_SIGN - (newSheet.ws.getD 0 (0,0,0,1,0)).1 = 3349785 := by decide +kernel
  rwa [e] at r

#print axioms newSheet_check
#print axioms remaining_new

end
end Uniform2752.Service.TariffRerun.New
