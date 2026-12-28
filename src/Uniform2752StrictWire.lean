import Uniform2752OwnerTables
import Uniform2752ReqImagesStatePolicy

/-!
The Draw-level owner-visit charges of `Uniform2754CallsPrice`, `Uniform2754CallsPrior`,
`Uniform2754CallsPackets` and the image price `statePrice` of `Uniform2754ImagesStatePolicy`, at the
2,752 strict row. The request is `RequestOf NSs` (the strict gate keeps `NSs` ranks); the
structural facts (`Follows`, `History`, `Physical`, `stateLaw`) are the 2,754 ones, which hold for
any rank count. The prices use `Uniform2752StrictCalls` (rows of `strict2752`, reserve 96),
`Uniform2752StrictGate` (failure at the sheet rate) and `Uniform2752OwnerTables` (owner fees at the
strict `Sr 0`).

* `mean_s`, `rejection_s`: the strict request's acceptance and the rejection bound.
* `Follows_moment`, `Follows_failure`, `Follows_charge`: a fresh search with physical keys.
* `History_charge`, `Physical_charge`: after weighting by prior observations, and on packet tables.
* `statePrice_s`: the stateful image visit costs at most `z w.row * fresh u`, given at most `96`
  extra calls per table (the FS reserve).
-/
set_option autoImplicit false

namespace Uniform2752.StrictWire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd share_merkle)
open Alias29.SearchCost Alt131
open Uniform2754 Uniform2754.Calls Uniform2754.Calls.Wire
open Uniform2752Req.Calls Uniform2752Req.Calls.Wire
open Uniform2752.StrictCalls (S fee reserve upper fresh_charge)
open Uniform2752.StrictGate (NSs failure_s transfer_s)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- The strict request. -/
abbrev SReq := RequestOf NSs

section request
variable (r : SReq)

theorem mean_s : (𝔼 v, bit r.good v) = ((KH * NSs : ℕ) : ℝ) / Tt := by
  have h := gate_mean (i:=4) (by decide) r.carry r.s r.range
  rw [r.count] at h
  exact h

theorem rejection_s (w : Width) :
    pr (fun p : Tape Node Ans w => Goodn merkleNodeOf rsd (shape w) p.1 ∧
      (outcome merkleNodeOf rsd r.good r.anyOffer p).2) ≤ StrictGate.risk := by
  refine pr_prod_le _ _ fun o => ?_
  by_cases g : Goodn merkleNodeOf rsd (shape w) o
  · simp only [g,true_and]
    have eg : (𝔼 v, bit r.good v) = StrictGate.hit := by
      rw [mean_s r,StrictGate.hit,Tt,Nat.cast_pow,Nat.cast_ofNat]
    have ea : (𝔼 v, bit r.anyOffer v) = (allHit 4 : ℝ) :=
      offer_mean (i:=4) (by decide) r.carry
    have hy : (allHit 4 : ℝ) ≤ 1 := by exact_mod_cast (offer_check 4 (by decide)).1
    have hxy : StrictGate.hit ≤ (allHit 4 : ℝ) := by
      norm_num [StrictGate.hit,allHit,layer,Tt,KH,A,NSs,Uniform2752.Bridge.strict,NX]
    have hu : 0 ≤ StrictGate.refuse := by unfold StrictGate.refuse; positivity
    have hb : (allHit 4 : ℝ) - StrictGate.hit ≤ (allHit 4 : ℝ) * StrictGate.refuse := by
      norm_num [StrictGate.hit,StrictGate.refuse,allHit,layer,Tt,KH,A,NSs,Uniform2752.Bridge.strict,NX]
    have z := failT_le r.good r.anyOffer (offer_sub 4 r.t r.s) eg ea hy hxy hu hb _
      (Goodn.nodup merkleNodeOf rsd g) 14
    rw [Goodn.len merkleNodeOf rsd g,(profile_eq w).2.1] at z
    refine le_trans ?_ z
    unfold pr
    refine ex_le_ex fun f => ?_
    simp only [outcome,walk_lost,failT,le_refl]
  · simp only [g,false_and]
    simpa [pr] using StrictGate.risk_nonneg
end request

/-! ### One fresh search with physical keys -/

section follows
variable {w : Width} {p : Place} {x : Bases} {r : SReq} {visit : Draw → Visit w}
    {fail : Draw → Bool}

theorem Follows_moment (ok : Follows w p x r visit fail) :
    (𝔼 h, R ^ (visit h).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w := by
  refine transfer_s merkleNodeOf rsd r.good balanced (mean_s r)
    (Uniform2752.OwnerTables.ownerPrice w) visit (tape w p x)
    (fun h => decide (exception w p x h)) (tape_law w p x) ?_ ?_
  · intro h h0
    have he := of_decide_eq_false h0
    exact ⟨by by_contra b; exact he (.inl b), (ok.work h he).trans (prefix_work ..)⟩
  · simpa only [prob,pr,decide_eq_true_eq] using exception_loss w p x

theorem Follows_failure (ok : Follows w p x r visit fail) : prob fail ≤ (S.rate 0 : ℝ) := by
  let miss (a : Tape Node Ans w) := Goodn merkleNodeOf rsd (shape w) a.1 ∧
    (outcome merkleNodeOf rsd r.good r.anyOffer a).2
  have eq : prob fail = pr (fun h => fail h) := by
    unfold prob pr
    apply expect_congr rfl
    intro h _
    split_ifs <;> simp_all
  rw [eq]
  refine (pr_mono (Q:=fun h => exception w p x h ∨ miss (tape w p x h)) ?_).trans
    ((pr_or _ _).trans ((add_le_add (exception_loss w p x)
      (((tape_law w p x).probability miss).le.trans (rejection_s r w))).trans ?_))
  · intro h f
    by_cases e : exception w p x h
    · exact .inl e
    · exact .inr ⟨by by_contra b; exact e (.inl b),ok.loss h e f⟩
  · rw [StrictGate.risk,←add_assoc]
    exact failure_s _ (by cases w <;> decide)

theorem Follows_charge (ok : Follows w p x r visit fail) (extra : Draw → ℕ)
    (he : ∀ h, extra h ≤ reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    stage visit extra fail s u ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) :=
  fresh_charge visit extra fail he (Follows_moment ok) (Follows_failure ok) hs hc hu
end follows

/-! ### Weighted by prior observations, and on packet tables -/

section history
variable {w : Width} {p : Place} {x : Draw → Bases} {r : Draw → SReq} {mass : Draw → ℝ}
    {visit : Draw → Visit w} {fail : Draw → Bool}

theorem History_charge (c : History w p x r mass visit fail) (extra : Draw → ℕ)
    (he : ∀ h, mass h ≠ 0 → extra h ≤ reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 h, mass h * payment (visit h) (extra h) (fail h) s u) ≤
      (𝔼 h, mass h) * ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  rw [resample (searchAt w p),expect_mul]
  refine expect_le_expect fun h _ => ?_
  change (𝔼 g, mass (newDraw w p h g) * payment (visit (newDraw w p h g))
    (extra (newDraw w p h g)) (fail (newDraw w p h g)) s u) ≤ _
  simp only [c.stable h,← mul_expect]
  by_cases m : mass h = 0
  · simp [m]
  have a (g : Draw) : extra (newDraw w p h g) ≤ reserve :=
    he _ (by rw [c.stable h g]; exact m)
  exact mul_le_mul_of_nonneg_left (Follows_charge (c.fresh h m) _ a hs hc hu) (c.nonneg h)
end history

section packets
variable {w : Width} {p : Place} {x : Table → Bases} {r : Table → SReq} {mass : Table → ℝ}
    {visit : Table → Visit w} {fail : Table → Bool}

theorem Physical_charge (c : Physical w p x r mass visit fail) (extra : Table → ℕ)
    (he : ∀ t, mass t ≠ 0 → extra t ≤ reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, mass t * payment (visit t) (extra t) (fail t) s u) ≤
      (𝔼 t, mass t) * ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  rw [← packets_law (fun t => mass t * payment (visit t) (extra t) (fail t) s u),
    ← packets_law mass]
  exact History_charge c.history (extra ∘ packets) (fun h => he (packets h)) hs hc hu
end packets

/-- **The stateful image visit at the strict row**, against `Plan.Budget.fresh`. -/
theorem statePrice_s (w : Width) (q : Place) (x : Table → Bases) (r : Table → SReq)
    (hx : Unread w q x) (hr : Unread w q r)
    (extra : Table → ℕ) (he : ∀ t, extra t ≤ reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 t, payment (Opening.stateAt w q x r t).1 (extra t) (Opening.stateAt w q x r t).2 s u) ≤
      ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  simpa using Physical_charge (Opening.stateLaw w q x r hx hr) extra (fun t _ => he t) hs hc hu

#print axioms mean_s
#print axioms Follows_moment
#print axioms Follows_failure
#print axioms Follows_charge
#print axioms History_charge
#print axioms Physical_charge
#print axioms statePrice_s

end
end Uniform2752.StrictWire
