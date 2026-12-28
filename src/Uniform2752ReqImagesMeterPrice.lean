import Uniform2754ImagesMeterPrice
import Uniform2752ReqImagesMeter
import Uniform2754ImagesMaximum
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsStopped
import Uniform2752ReqCallsPackets
import Uniform2752ReqImagesOffers
import Uniform2752ReqImagesReceipt
import Uniform2752ReqImagesBilled
import Uniform2752ReqImagesDirectCharge
import Uniform2752ReqImagesTotalDemand

/-! Copy of `Uniform2754ImagesMeterPrice` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable (w : Width) (p : Place)
theorem meterExact (x : Bases) {n : ℕ} (r : RequestOf n) (t : Table) :
    (meter w p x r t).work = used w p x r t := by
  rw [measured,min_eq_left]
  exact Nat.add_le_add_right (rootCap ..) _

variable (x : Table → Bases) {n : ℕ} (r : Table → RequestOf n) (mass : Table → ℝ)
def invoice (t : Table) := meter w p (x t) (r t) t
theorem invoiceLaw (hn : ∀ t, 0 ≤ mass t) (hm : Unread w p mass)
    (hx : Unread w p x) (hr : Unread w p r) :
    Physical w p x r mass (invoice w p x r) (physicalFailure w p x r) where
  nonneg := hn
  stable := hm
  base := hx
  request := hr
  work h _ ok := by
    rw [invoice,meterExact,exactCharge _ _ _ h ok]
  loss h _ ok := by rw [physicalFailure,←identical _ _ _ _ h ok];exact id

#print axioms meterExact
end
end Uniform2752Req.Calls.Wire.Opening
