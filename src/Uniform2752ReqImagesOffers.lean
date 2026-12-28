import Uniform2754ImagesOffers
import Uniform2754ImagesLevels
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice
import Uniform2752ReqCallsPrior
import Uniform2752ReqCallsPackets
import Uniform2752ReqImagesReceipt
import Uniform2752ReqImagesBilled

/-! Copy of `Uniform2754ImagesOffers` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire Uniform2754.Calls.Wire.Opening

namespace Uniform2752Req.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) {n : ℕ} (r : RequestOf n)

def physicalOutcome (t : Table) :=
  Calls.walk r.good r.anyOffer (readUpper p t .offer) (directOffers w p x t) 14

private theorem transferOffers {s : Shp} {D : Cell → Prop} (eq : s = shape w)
    (a : Reader Cell Ans (Indexed s) D) (h : Draw) :
    outcome merkleNodeOf rsd r.good r.anyOffer ((retarget eq a).get h) =
      Calls.walk r.good r.anyOffer (a.get h).2 (lst merkleNodeOf rsd s (a.get h).1) 14 := by
  subst s
  rfl

theorem identical (h : Draw) (e : ¬exception w p x h) :
    outcome merkleNodeOf rsd r.good r.anyOffer (tape w p x h) =
      physicalOutcome w p x r (packets h) := by
  have j := (sizes w).2
  refine (transferOffers w r (whole_eq w) (sampleAll w p x) h).trans ?_
  simp only [sampleAll,branch_eq,whole]
  erw [pairInputs (s:=tree w (levels w)) 7 722181]
  rw [listsEqual w p x h e _ 0 _ _ (by omega),listsEqual w p x h e _ 1 _ _ (by omega)]
  rfl
#print axioms identical
end
end Uniform2752Req.Calls.Wire.Opening
