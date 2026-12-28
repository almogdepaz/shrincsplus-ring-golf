import Uniform2754CallsPrice
import Uniform2754CallsMiddle
import Uniform2752ReqCallsGate

/-! Copy of `Uniform2754CallsPrice` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/

/-! One fresh search with physical keys and auxiliary completions.
Allow arbitrary outcomes on exceptional draws, paying the hard work
cap and the full failure event. -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire

namespace Uniform2752Req.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Ans Node merkleNodeOf rsd share_merkle)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 2600

variable (w : Width) (p : Place) (x : Bases) {n : ℕ} (r : RequestOf n)

def examined (h : Draw) : Visit w :=
  prefixVisit merkleNodeOf rsd r.good r.anyOffer (tape w p x h)

def rejected (h : Draw) : Bool :=
  (outcome merkleNodeOf rsd r.good r.anyOffer (tape w p x h)).2

/-- Only the good path needs a examined comparison. No assumption on
the correlation of rejection, collision and the realized cost. -/
structure Follows (visit : Draw → Visit w) (fail : Draw → Bool) : Prop where
  work : ∀ h, ¬ exception w p x h → (visit h).work ≤ (examined w p x r h).work
  loss : ∀ h, ¬ exception w p x h → fail h → rejected w p x r h


def billedVisit (h : Draw) :=
  if exception w p x h then capVisit w else examined w p x r h

def billedFail (h : Draw) := decide (exception w p x h) || rejected w p x r h

theorem reference : Follows w p x r (billedVisit w p x r) (billedFail w p x r) where
  work h e := by rw [billedVisit,if_neg e]
  loss h e := by simp [billedFail,e]

#print axioms reference
end
end Uniform2752Req.Calls.Wire
