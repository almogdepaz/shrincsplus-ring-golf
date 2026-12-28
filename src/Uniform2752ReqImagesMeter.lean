import Uniform2754ImagesMeter
import Uniform2752ReqImagesTotalDemand
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsStopped
import Uniform2752ReqCallsPackets
import Uniform2752ReqImagesOffers
import Uniform2752ReqImagesReceipt
import Uniform2752ReqImagesBilled
import Uniform2752ReqImagesDirectCharge

/-! Copy of `Uniform2754ImagesMeter` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable (w : Width)
variable (p : Place) (x : Bases) {n : ℕ} (r : RequestOf n) (t : Table)
theorem countFits : (physicalOutcome w p x r t).1 ≤ 722181 := by
  obtain ⟨a,b⟩ := walk_le r.good r.anyOffer (readUpper p t .offer) (directOffers w p x t) 14
  exact a.trans (b.trans (by unfold directOffers combine;rw [List.length_take];exact min_le_left _ _))

def meter : Visit w where
  base := full _ (fixed_unique w)
  below := limited w (rootDemand w p x t (physicalOutcome w p x r t).1)
  offers := indices _ (countFits w p x r t)
  distinct := indices_once _ _
  replay := if (physicalOutcome w p x r t).2 then none else
    (indices _ (countFits w p x r t)).getLast?
  accepted := by intro i u;split at u <;> simp_all

theorem measured : (meter w p x r t).work =
    min (used w p x r t) (cost (search w) + (physicalOutcome w p x r t).1) := by
  simp only [Visit.work,meter,limitedLen,indices_len,used]
  omega
#print axioms measured
end
end Uniform2752Req.Calls.Wire.Opening
