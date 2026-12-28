import Uniform2754CallsPrior
import Uniform2754CallsLocal
import Uniform2752ReqCallsGate
import Uniform2752ReqCallsPrice

/-! Copy of `Uniform2754CallsPrior` with the request gate generalised to `RequestOf n` (new file; the module on main
is unchanged). -/

/-! Bound a fresh visit after weighting by prior observations. This
includes histories of probability zero without normalizing or dividing
by the probability of reaching a history. -/
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire

namespace Uniform2752Req.Calls.Wire
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 440000

variable {w : Width} {p : Place} {x : Draw → Bases} {n : ℕ} {r : Draw → RequestOf n}
    {mass : Draw → ℝ} {visit : Draw → Visit w} {fail : Draw → Bool}

structure History (w : Width) (p : Place) (x : Draw → Bases) (r : Draw → RequestOf n)
    (mass : Draw → ℝ) (visit : Draw → Visit w) (fail : Draw → Bool) : Prop where
  nonneg : ∀ h, 0 ≤ mass h
  stable : Outside w p mass
  base : Outside w p x
  request : Outside w p r
  work : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h →
    (visit h).work ≤ (examined w p (x h) (r h) h).work
  loss : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h →
    fail h → rejected w p (x h) (r h) h

variable (c : History w p x r mass visit fail)

include c in
theorem History.fresh (h : Draw) (hm : mass h ≠ 0) :
    Follows w p (x h) (r h) (visit ∘ newDraw w p h) (fail ∘ newDraw w p h) := by
  have a (g : Draw) : mass (newDraw w p h g) ≠ 0 := by rw [c.stable h g]; exact hm
  have b (g : Draw) (e : ¬ exception w p (x h) g) :
      ¬ exception w p (x (newDraw w p h g)) (newDraw w p h g) := by
    rw [c.base h g,new_exception]
    exact e
  constructor
  · intro g e
    have z := c.work _ (a g) (b g e)
    rw [c.base h g,c.request h g,examined,new_tape] at z
    exact z
  · intro g e f
    have z := c.loss _ (a g) (b g e) f
    rw [c.base h g,c.request h g,rejected,new_tape] at z
    exact z

theorem adaptive (hx : Outside w p x) (hr : Outside w p r)
    (hm : Outside w p mass) (hn : ∀ h, 0 ≤ mass h) :
    History w p x r mass (fun h => billedVisit w p (x h) (r h) h)
      (fun h => billedFail w p (x h) (r h) h) where
  nonneg := hn
  stable := hm
  base := hx
  request := hr
  work h _ := (reference w p (x h) (r h)).work h
  loss h _ := (reference w p (x h) (r h)).loss h

#print axioms adaptive
end
end Uniform2752Req.Calls.Wire
