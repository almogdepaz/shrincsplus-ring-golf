import Uniform2754ImagesReceipt
import Uniform2754ImagesSaved
import Uniform2752ReqImagesBilled
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsPackets

/-! Copy of `Uniform2754ImagesReceipt` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open Alias29.U2754.Images.Format (Sig)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
variable (w : Width) (p : Place) (x : Bases) (h : Draw) (o : Fin 64)
theorem receipt (q : Sig) {n : ℕ} (r : RequestOf n) (b : o.val < w.owners)
    (e : billedFail w p x r h = false) (k : Fin (rootCount w))
    (u v : Bool) (i j : Fin 8) :
    let z := chosen (h ∘ physical) (widen p) o w (x o).1 (x o).2 k u v i j
    let f := chosenFits (h ∘ physical) (widen p) o w (x o).1 (x o).2 k u v i j
    verifyTwo (h ∘ physical) (widen p) o u v (pick v (pick u (x o))) i j
      (Alias29.U2754.Images.Format.emit (install q z f)) = some (entry w p x h o k) := by
  have g := ready w p x h o r b e
  exact roundtrip (h ∘ physical) (widen p) o q w (x o).1 (x o).2 k u v i j g.1 g.2
#print axioms receipt
end
end Uniform2752Req.Calls.Wire.Opening
