import Uniform2754ImagesBilled
import Uniform2754ImagesAllGood
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsPackets

/-! Copy of `Uniform2754ImagesBilled` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable (w : Width) (p : Place) (x : Bases) (h : Draw) (o : Fin 64)
theorem ready {n : ℕ} (r : RequestOf n) (b : o.val < w.owners) (e : billedFail w p x r h = false) :
    valid (menu (h ∘ physical) w (widen p) (sub o 0) (x o).1) ∧
    valid (menu (h ∘ physical) w (widen p) (sub o 1) (x o).2) := by
  have ne : ¬exception w p x h := fun t => by simp [billedFail,t] at e
  exact applies w p x h o b ne
#print axioms ready
end
end Uniform2752Req.Calls.Wire.Opening
