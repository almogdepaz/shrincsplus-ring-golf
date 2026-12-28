import Uniform2754ImagesTotalDemand
import Uniform2754ImagesBudget
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsStopped
import Uniform2752ReqCallsPackets
import Uniform2752ReqImagesOffers
import Uniform2752ReqImagesReceipt
import Uniform2752ReqImagesBilled
import Uniform2752ReqImagesDirectCharge

/-! Copy of `Uniform2754ImagesTotalDemand` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases)
variable (h : Draw)
def used {n : ℕ} (r : RequestOf n) (a : Table) :=
  let n := (physicalOutcome w p x r a).1
  rootDemand w p x a n + n

theorem exactCharge (e : ¬exception w p x h) {n : ℕ} (r : RequestOf n) :
    (examined w p x r h).work = used w p x r (packets h) := by
  simp only [examined,prefixVisit,Visit.work,indices_len,scanTrace,emitted]
  rw [rootCost w p x h e,identical w p x r h e]
  rfl
#print axioms exactCharge
end
end Uniform2752Req.Calls.Wire.Opening
