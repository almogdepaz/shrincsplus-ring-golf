import Uniform2754CallsPackets
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice

/-! Copy of `Uniform2754CallsPackets` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/

/-! Eliminate the auxiliary completion coordinates from the expectation.
Every input, weight, count and outcome below lives on the packet table. -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire

namespace Uniform2752Req.Calls.Wire
open Alias29.Shortage (Ans)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 360000

variable {A B : Type} {w v : Width} {p q : Place}

variable {x : Table → Bases} {n : ℕ} {r : Table → RequestOf n} {mass : Table → ℝ}
    {visit : Table → Visit w} {fail : Table → Bool}

structure Physical (w : Width) (p : Place) (x : Table → Bases) (r : Table → RequestOf n)
    (mass : Table → ℝ) (visit : Table → Visit w) (fail : Table → Bool) : Prop where
  nonneg : ∀ a, 0 ≤ mass a
  stable : Unread w p mass
  base : Unread w p x
  request : Unread w p r
  work : ∀ h, mass (packets h) ≠ 0 → ¬ exception w p (x (packets h)) h →
    (visit (packets h)).work ≤ (examined w p (x (packets h)) (r (packets h)) h).work
  loss : ∀ h, mass (packets h) ≠ 0 → ¬ exception w p (x (packets h)) h →
    fail (packets h) → rejected w p (x (packets h)) (r (packets h)) h

theorem Physical.history (c : Physical w p x r mass visit fail) :
    History w p (x ∘ packets) (r ∘ packets) (mass ∘ packets) (visit ∘ packets) (fail ∘ packets) :=
  ⟨fun h => c.nonneg (packets h),c.stable.outside,c.base.outside,c.request.outside,c.work,c.loss⟩

end
end Uniform2752Req.Calls.Wire
