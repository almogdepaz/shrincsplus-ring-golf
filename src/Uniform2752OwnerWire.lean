import Uniform2752StrictWire
import Uniform2752OwnerGateExt

/-!
`Uniform2752StrictWire` with the completion pass counted as work (docs/reduction/FSOwnerCount2752.md,
section 5): the owner visit at a draw or a packet table is an `OwnerRun` whose 2,754 trace `v` is the
visit of the 2,754 structural facts (`Follows`, `History`, `Physical`, `stateLaw`), and whose
second-pass count is `0` off the exception draws (the good-tape claim of section 4, a hypothesis
here). The payment counts the run's physical calls; no FS reserve is assumed.

* `paymentRun`: the stage payment of an owner run.
* `follows_moment`, `follows_charge`: a fresh search with physical keys.
* `history_charge`, `physical_charge`: after weighting by prior observations, and on packet tables.
* `stateRun`: the stateful image visit costs at most `z w.row * fresh u`.

The plan-level budget with these attempts is in `Uniform2752OwnerWirePlan`.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerWire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd share_merkle)
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire
open Uniform2752Req.Calls Uniform2752Req.Calls.Wire
open Uniform2752.StrictCalls (S fee upper)
open Uniform2752.StrictWire (SReq mean_s Follows_failure)
open Uniform2752.OwnerStage (OwnerRun owner_fresh work_max)
open Uniform2752.OwnerGateExt (transfer_ext ownerPriceExt)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

/-- The stage payment of an owner run: its physical calls, then the retry or the success. -/
def paymentRun {w : Width} (t : OwnerRun w) (lost : Bool) (s u : ℝ) :=
  if lost then R ^ (t.physical + Alt131.sibC 0) * u else R ^ t.physical * s

section follows
variable {w : Width} {p : Place} {x : Bases} {r : SReq} {run : Draw → OwnerRun w}
    {fail : Draw → Bool}

theorem follows_moment (ok : Follows w p x r (fun h => (run h).v) fail)
    (hsec : ∀ h, ¬ exception w p x h → (run h).second = 0) :
    (𝔼 h, R ^ (run h).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w := by
  refine transfer_ext merkleNodeOf rsd r.good balanced (mean_s r) (ownerPriceExt w)
    (fun h => (run h).work) (tape w p x) (fun h => decide (exception w p x h))
    ?_ ?_ ?_ ?_
  · exact tape_law w p x
  · intro h h0
    have he := of_decide_eq_false h0
    refine ⟨by by_contra b; exact he (.inl b), ?_⟩
    change (run h).v.work + (run h).second ≤ _
    rw [hsec h he, add_zero]
    exact (ok.work h he).trans (prefix_work ..)
  · intro h
    have := (run h).work_le
    have := work_max w
    omega
  · simpa only [prob,pr,decide_eq_true_eq] using exception_loss w p x

theorem follows_charge (ok : Follows w p x r (fun h => (run h).v) fail)
    (hsec : ∀ h, ¬ exception w p x h → (run h).second = 0)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 h, paymentRun (run h) (fail h) s u) ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) :=
  owner_fresh (fun h => (run h).physical) (fun h => (run h).work) fail w
    (fun h => (run h).padded) (fun h => (run h).fail_cap) (follows_moment ok hsec)
    (Follows_failure ok) hs hc hu
end follows

section history
variable {w : Width} {p : Place} {x : Draw → Bases} {r : Draw → SReq} {mass : Draw → ℝ}
    {run : Draw → OwnerRun w} {fail : Draw → Bool}

theorem history_charge (c : History w p x r mass (fun h => (run h).v) fail)
    (hsec : ∀ h, mass h ≠ 0 → ¬ exception w p (x h) h → (run h).second = 0)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 h, mass h * paymentRun (run h) (fail h) s u) ≤
      (𝔼 h, mass h) * ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  rw [resample (searchAt w p),expect_mul]
  refine expect_le_expect fun h _ => ?_
  change (𝔼 g, mass (newDraw w p h g) * paymentRun (run (newDraw w p h g))
    (fail (newDraw w p h g)) s u) ≤ _
  simp only [c.stable h,← mul_expect]
  by_cases m : mass h = 0
  · simp [m]
  have a (g : Draw) (e : ¬ exception w p (x h) g) : (run (newDraw w p h g)).second = 0 := by
    refine hsec _ (by rw [c.stable h g]; exact m) ?_
    rw [c.base h g,new_exception]
    exact e
  exact mul_le_mul_of_nonneg_left
    (follows_charge (run := fun g => run (newDraw w p h g)) (c.fresh h m) a hs hc hu) (c.nonneg h)
end history

section packets
variable {w : Width} {p : Place} {x : Table → Bases} {r : Table → SReq} {mass : Table → ℝ}
    {run : Table → OwnerRun w} {fail : Table → Bool}

theorem physical_charge (c : Physical w p x r mass (fun t => (run t).v) fail)
    (hsec : ∀ h, mass (packets h) ≠ 0 → ¬ exception w p (x (packets h)) h →
      (run (packets h)).second = 0)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * paymentRun (run t) (fail t) s u) ≤
      (𝔼 t, mass t) * ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  rw [← packets_law (fun t => mass t * paymentRun (run t) (fail t) s u), ← packets_law mass]
  exact history_charge (run := run ∘ packets) c.history hsec hs hc hu
end packets

/-- **The stateful image visit with its completion pass**, against `Plan.Budget.fresh`. -/
theorem stateRun (w : Width) (q : Place) (x : Table → Bases) (r : Table → SReq)
    (hx : Unread w q x) (hr : Unread w q r) (run : Table → OwnerRun w)
    (hv : ∀ t, (run t).v = (Opening.stateAt w q x r t).1)
    (hsec : ∀ h, ¬ exception w q (x (packets h)) h → (run (packets h)).second = 0)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, paymentRun (run t) (Opening.stateAt w q x r t).2 s u) ≤
      ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  have e : (fun t => (run t).v) = fun t => (Opening.stateAt w q x r t).1 := funext hv
  have c := Opening.stateLaw w q x r hx hr
  rw [← e] at c
  simpa using physical_charge c (fun h _ => hsec h) hs hc hu

#print axioms follows_moment
#print axioms follows_charge
#print axioms history_charge
#print axioms physical_charge
#print axioms stateRun

end
end Uniform2752.OwnerWire
