import Uniform2754ImagesOnlineAPI
import Uniform2752ReqImagesOnlinePrice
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
import Uniform2752ReqImagesLocalPrice
import Uniform2752ReqImagesOnlineVisit
import Uniform2752ReqImagesSupplyRoot
import Uniform2752ReqImagesTotalDemand

/-! Copy of `Uniform2754ImagesOnlineAPI` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Table → Bases) {n : ℕ} (r : Table → RequestOf n) (t : Table)
def liveVisit := (onlineAt w p x r t).1
def liveFail := (onlineAt w p x r t).2
theorem liveBase : (liveVisit w p x r t).base.calls.length = cost (fixed w) := by
  unfold liveVisit onlineAt onlineVisit
  split
  · exact full_len _ (fixed_unique _)
  · split <;> exact full_len _ (fixed_unique _)
theorem liveGood (h : Draw) (e : ¬exception w p (x (packets h)) h) :
    liveVisit w p x r (packets h) = chargeAt w p x r (packets h) ∧
    liveFail w p x r (packets h) = failAt w p x r (packets h) := by
  have q := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr e
  simp only [liveVisit,liveFail,onlineAt,chargeAt,failAt,restrictPackets,onlineVisitGood _ _ _ _ _ q,and_self]
#print axioms liveBase
#print axioms liveGood
end
end Uniform2752Req.Calls.Wire.Opening
