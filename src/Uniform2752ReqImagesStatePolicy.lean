import Uniform2754ImagesStatePolicy
import Uniform2752ReqImagesStateRoot
import Uniform2752ReqImagesOnlineAPI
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
import Uniform2752ReqImagesOnlinePrice
import Uniform2752ReqImagesSupplyRoot
import Uniform2752ReqImagesTotalDemand

/-! Copy of `Uniform2754ImagesStatePolicy` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
variable (w : Width) (p : Place) (x : Bases) {n : ℕ} (r : RequestOf n) (a : Table)
def stateVisit : Visit w × Bool :=
  match streamed w p x r a with
  | none => (capVisit w,true)
  | some (v,d) =>
    if b : v.1 ≤ 722181 then (measuredVisit w p x a v.1 d.position v.2 b,v.2)
    else (capVisit w,true)

theorem stateVisitGood (h : Draw) (e : ¬exception w p x h) :
    stateVisit w p x r (packets h) =
      (meter w p x r (packets h),(physicalOutcome w p x r (packets h)).2) := by
  obtain ⟨m,g,q⟩ := streamedGood w p x r h e
  rw [stateVisit]
  rw [g]
  dsimp only
  rw [dif_pos (countFits ..),q]
  rfl
#print axioms stateVisitGood
variable (w : Width) (p : Place) (x : Table → Bases) (r : Table → RequestOf n)

def stateAt (t : Table) := stateVisit w p (x t) (r t) (relevant w p t)
theorem stateLaw (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r (fun _ => 1) (fun t => (stateAt w p x r t).1)
      (fun t => (stateAt w p x r t).2) where
  nonneg _ := zero_le_one
  stable _ _ _ := rfl
  base := hx
  request := hr
  work h m ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [stateAt,restrictPackets,stateVisitGood _ _ _ _ _ e]
    exact (localLaw w p x r hx hr).work h m ok
  loss h m ok := by
    have e := (new_exception w p (x (packets h)) (fun _ => 0) h).not.mpr ok
    rw [stateAt,restrictPackets,stateVisitGood _ _ _ _ _ e]
    exact (localLaw w p x r hx hr).loss h m ok

end
end Uniform2752Req.Calls.Wire.Opening
