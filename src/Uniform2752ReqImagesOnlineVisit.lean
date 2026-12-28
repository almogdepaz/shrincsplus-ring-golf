import Uniform2754ImagesOnlineVisit
import Uniform2752ReqImagesSupplyRoot
import Uniform2752ReqImagesLocalPrice
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsStopped
import Uniform2752ReqCallsPackets
import Uniform2752ReqImagesOffers
import Uniform2752ReqImagesMeter
import Uniform2752ReqImagesMeterPrice
import Uniform2752ReqImagesReceipt
import Uniform2752ReqImagesBilled
import Uniform2752ReqImagesDirectCharge
import Uniform2752ReqImagesTotalDemand

/-! Copy of `Uniform2754ImagesOnlineVisit` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Bases) {n : ℕ} (r : RequestOf n) (a : Table)
def onDemand :=
  let l := directList w p x a (levels w) 0
  let u := directList w p x a (levels w) 1
  online p r a (capAt w (levels w)) (Stream.pull l u)
def onlineVisit : Visit w × Bool :=
  match onDemand w p x r a with
  | none => (capVisit w,true)
  | some (v,d) =>
    if b : v.1 ≤ 722181 then (measuredVisit w p x a v.1 d.position v.2 b,v.2)
    else (capVisit w,true)

theorem onlineVisitGood (h : Draw) (e : ¬exception w p x h) :
    onlineVisit w p x r (packets h) =
      (meter w p x r (packets h),(physicalOutcome w p x r (packets h)).2) := by
  obtain ⟨m,g,q⟩ := online_ok w p x r h e
  rw [onlineVisit,onDemand]
  rw [g]
  dsimp only
  rw [dif_pos (countFits ..),q]
  rfl
#print axioms onlineVisitGood
end
end Uniform2752Req.Calls.Wire.Opening
