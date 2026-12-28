import Uniform2754ImagesLocalPrice
import Uniform2752ReqImagesMeterPrice
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsStopped
import Uniform2752ReqCallsPackets
import Uniform2752ReqImagesOffers
import Uniform2752ReqImagesMeter
import Uniform2752ReqImagesReceipt
import Uniform2752ReqImagesBilled
import Uniform2752ReqImagesDirectCharge
import Uniform2752ReqImagesTotalDemand

/-! Copy of `Uniform2754ImagesLocalPrice` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 6000
open scoped Classical
variable (w : Width) (p : Place)
variable (x : Table → Bases) {n : ℕ} (r : Table → RequestOf n)
def chargeAt (t : Table) := meter w p (x t) (r t) (relevant w p t)
def failAt (t : Table) := (physicalOutcome w p (x t) (r t) (relevant w p t)).2
theorem localLaw (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r (fun _ => 1) (chargeAt w p x r) (failAt w p x r) where
  nonneg _ := zero_le_one
  stable _ _ _ := rfl
  base := hx
  request := hr
  work h _ ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [chargeAt,meterExact,restrictPackets,←exactCharge _ _ _ _ e]
    simp only [examined,new_tape,le_refl]
  loss h _ ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [failAt,restrictPackets,←identical _ _ _ _ _ e,new_tape,rejected]
    exact id

end
end Uniform2752Req.Calls.Wire.Opening
