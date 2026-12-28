import Uniform2752PhysPrefix
import Uniform2752PhysSelect

/-!
The redesign's run budget with the owner and HT0 stage prices discharged by the two-prefix
argument (`PhysPrefix.owner_stage`, `PhysPrefix.ht0_stage`) and the selector discharged by the
concrete digest selector (`PhysSelect.selector`).

* `PrefixFacts i B d ok S cap`: the prefix-stage facts (e1)-(e9) for one stage block `B` with
  debit `d` and outcome `ok`: `B ≃ Λ × Δ` (lists and draws), an old search `(d', ok')`, the same
  coupling, debit `≤ cap`, old success price `≤ S`, `pr bad ≤ L i`, `pr G ≤ 1/8192`, the draw counts,
  the per-list miss bounds and the refusal bound.
* `owner_of_facts`, `ht0_of_facts`: the owner and HT0 stage prices `(z_w α, z_w β)`, `(a₁, f₁)`.
* `StageLaws`, `SharedLaws`: HT2/HT1 fresh laws (f) at the fresh outer stages, `PrefixFacts` at
  HT0 and owner.
* `FreshRecord`, `SharedRecord`: the four-block product (d), with `Replayed` (g) for shared.
* `redesign_run`: `R·run ≤ R^3349798` from plans whose kind is `PhysSelect.kind` at a history of
  length `j`, with `FreshRecord` / `SharedRecord` for every paid digest.
-/
set_option autoImplicit false

namespace Uniform2752.PhysStages
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame Attempt widthIndex run)
open Uniform2752.PhysSheet (Phys)
open Uniform2752.PhysVisit (Visit4)
open Uniform2752.PhysPlan (Kind Plan freshA freshF FreshVisit SharedVisit Replayed FreshUpTo)
open Uniform2752.PhysRedesign (physRedesign physRedesign_valid)
open Uniform2752.PhysPrefix (L hrate qr Nnew Oold)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section

/-- **The prefix-stage facts** (e1)-(e9) for one stage block. -/
def PrefixFacts (i : ℕ) (B : Type) (d : B → ℕ) (ok : B → Bool) (S : ℝ) (cap : ℕ) : Prop :=
  ∃ (Λ Δ : Type) (_ : Fintype Λ) (_ : Fintype Δ) (_ : Nonempty Λ) (_ : Nonempty Δ)
    (e : B ≃ Λ × Δ) (d' : Λ × Δ → ℕ) (ok' : Λ × Δ → Bool) (bad G : Λ → Prop) (n n' : Λ → ℕ)
    (refuse : Λ × Δ → Prop),
    (∀ p, ok' p = true → d (e.symm p) = d' p ∧ ok (e.symm p) = true) ∧
    (∀ p, d (e.symm p) ≤ cap) ∧
    (𝔼 p, if ok' p then R ^ d' p else 0) ≤ S ∧
    pr bad ≤ (L i : ℝ) ∧ pr G ≤ 1/8192 ∧
    (∀ ℓ, ¬ bad ℓ → Oold i ≤ n ℓ) ∧ (∀ ℓ, ¬ bad ℓ → ¬ G ℓ → Nnew i ≤ n ℓ) ∧
    (∀ ℓ, ¬ bad ℓ → Oold i ≤ n' ℓ) ∧
    (∀ ℓ, ¬ bad ℓ → pr (fun δ => ok (e.symm (ℓ, δ)) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate i : ℚ) : ℝ) ^ (n ℓ)) ∧
    (∀ ℓ, ¬ bad ℓ → pr (fun δ => ok' (ℓ, δ) = false ∧ ¬ refuse (ℓ, δ)) ≤
      ((1 - hrate i : ℚ) : ℝ) ^ (n' ℓ)) ∧
    pr refuse ≤ (qr i : ℝ) ^ 14

/-- The owner's old success price and debit cap at width `w`. -/
def ownerS (w : Width) : ℝ := ((physRedesign.S.z w.row * physRedesign.S.Sr 0 : ℚ) : ℝ)
def ownerCap (w : Width) : ℕ := (physRedesign.S.ws.getD w.row (0,0,0,1,0)).1 + 1250000
def ht0S : ℝ := ((physRedesign.S.Sr 1 * physRedesign.S.zT 0 : ℚ) : ℝ)

theorem owner_of_facts (w : Width) {B : Type} [Fintype B] {d : B → ℕ} {ok : B → Bool}
    (h : PrefixFacts 0 B d ok (ownerS w) (ownerCap w)) {X u : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u) :
    (𝔼 b, R ^ d b * (if ok b then X else u)) ≤
      freshA physRedesign w 0 * X + freshF physRedesign w 0 * u := by
  obtain ⟨Λ, Δ, _, _, _, _, e, d', ok', bad, G, n, n', refuse,
    same, debit, old, hbad, hG, hn, hN, hn', draw, draw', hq⟩ := h
  refine ((ex_equiv e.symm (fun b => R ^ d b * (if ok b then X else u))).symm).trans_le ?_
  exact Uniform2752.PhysPrefix.owner_stage w (fun p => d (e.symm p)) d'
    (fun p => ok (e.symm p)) ok' bad G n n' refuse same debit old hbad hG hn hN hn' draw draw' hq
    hX hu

theorem ht0_of_facts (w : Width) {B : Type} [Fintype B] {d : B → ℕ} {ok : B → Bool}
    (h : PrefixFacts 1 B d ok ht0S 1870411) {X u : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u) :
    (𝔼 b, R ^ d b * (if ok b then X else u)) ≤
      freshA physRedesign w 1 * X + freshF physRedesign w 1 * u := by
  obtain ⟨Λ, Δ, _, _, _, _, e, d', ok', bad, G, n, n', refuse,
    same, debit, old, hbad, hG, hn, hN, hn', draw, draw', hq⟩ := h
  refine ((ex_equiv e.symm (fun b => R ^ d b * (if ok b then X else u))).symm).trans_le ?_
  exact Uniform2752.PhysPrefix.ht0_stage w (fun p => d (e.symm p)) d'
    (fun p => ok (e.symm p)) ok' bad G n n' refuse same debit old hbad hG hn hN hn' draw draw' hq
    hX hu

variable {H : Type}

/-- **Stage laws of a fresh visit**: HT2 and HT1 fresh laws (f), prefix facts at HT0 and owner. -/
structure StageLaws (w : Width) {B3 B2 B1 B0 : Type} [Fintype B3] [Fintype B2] [Fintype B1]
    [Fintype B0] (v : Visit4 B3 B2 B1 B0 H) (u : ℝ) : Prop where
  s3 : ∀ X : ℝ, 1 ≤ X → (𝔼 b3, R ^ v.d3 b3 * (if v.ok3 b3 then X else u)) ≤
    freshA physRedesign w 3 * X + freshF physRedesign w 3 * u
  s2 : ∀ b3, v.ok3 b3 = true → ∀ X : ℝ, 1 ≤ X →
    (𝔼 b2, R ^ v.d2 b3 b2 * (if v.ok2 b3 b2 then X else u)) ≤
      freshA physRedesign w 2 * X + freshF physRedesign w 2 * u
  s1 : ∀ b3 b2, v.ok3 b3 = true → v.ok2 b3 b2 = true →
    PrefixFacts 1 B1 (v.d1 b3 b2) (v.ok1 b3 b2) ht0S 1870411
  s0 : ∀ b3 b2 b1, v.ok3 b3 = true → v.ok2 b3 b2 = true → v.ok1 b3 b2 b1 = true →
    PrefixFacts 0 B0 (v.d0 b3 b2 b1) (v.ok0 b3 b2 b1) (ownerS w) (ownerCap w)

/-- **Stage laws of a shared visit at stratum `i`**: the fresh tail `k ≤ i`. -/
structure SharedLaws (w : Width) {B3 B2 B1 B0 : Type} [Fintype B3] [Fintype B2] [Fintype B1]
    [Fintype B0] (v : Visit4 B3 B2 B1 B0 H) (i : ℕ) (u : ℝ) : Prop where
  s2 : 2 ≤ i → ∀ b3, v.ok3 b3 = true → ∀ X : ℝ, 1 ≤ X →
    (𝔼 b2, R ^ v.d2 b3 b2 * (if v.ok2 b3 b2 then X else u)) ≤
      freshA physRedesign w 2 * X + freshF physRedesign w 2 * u
  s1 : 1 ≤ i → ∀ b3 b2, v.ok3 b3 = true → v.ok2 b3 b2 = true →
    PrefixFacts 1 B1 (v.d1 b3 b2) (v.ok1 b3 b2) ht0S 1870411
  s0 : ∀ b3 b2 b1, v.ok3 b3 = true → v.ok2 b3 b2 = true → v.ok1 b3 b2 b1 = true →
    PrefixFacts 0 B0 (v.d0 b3 b2 b1) (v.ok0 b3 b2 b1) (ownerS w) (ownerCap w)

theorem StageLaws.priced {w : Width} {B3 B2 B1 B0 : Type} [Fintype B3] [Fintype B2] [Fintype B1]
    [Fintype B0] {v : Visit4 B3 B2 B1 B0 H} {u : ℝ} (hu : 0 ≤ u) (h : StageLaws w v u) :
    v.Priced (freshA physRedesign w) (freshF physRedesign w) u :=
  ⟨h.s3, h.s2,
    fun b3 b2 o3 o2 _ hX => ht0_of_facts w (h.s1 b3 b2 o3 o2) (zero_le_one.trans hX) hu,
    fun b3 b2 b1 o3 o2 o1 _ hX => owner_of_facts w (h.s0 b3 b2 b1 o3 o2 o1)
      (zero_le_one.trans hX) hu⟩

theorem SharedLaws.upTo {w : Width} {B3 B2 B1 B0 : Type} [Fintype B3] [Fintype B2] [Fintype B1]
    [Fintype B0] {v : Visit4 B3 B2 B1 B0 H} {i : ℕ} {u : ℝ} (hu : 0 ≤ u) (h : SharedLaws w v i u) :
    FreshUpTo v i (freshA physRedesign w) (freshF physRedesign w) u :=
  ⟨h.s2,
    fun hi b3 b2 o3 o2 _ hX => ht0_of_facts w (h.s1 hi b3 b2 o3 o2) (zero_le_one.trans hX) hu,
    fun b3 b2 b1 o3 o2 o1 _ hX => owner_of_facts w (h.s0 b3 b2 b1 o3 o2 o1)
      (zero_le_one.trans hX) hu⟩

variable {Ω : Type} [Fintype Ω]

/-- **A fresh paid record** (d): four uniform blocks with the stage laws. -/
def FreshRecord (p : Plan H Ω) (a : BitVec 256) (w : Width) (u : ℚ) : Prop :=
  ∃ (B3 B2 B1 B0 : Type) (_ : Fintype B3) (_ : Fintype B2) (_ : Fintype B1) (_ : Fintype B0)
    (_ : Nonempty B3) (_ : Nonempty B2) (_ : Nonempty B1) (_ : Nonempty B0)
    (e : Ω ≃ B3 × B2 × B1 × B0) (v : Visit4 B3 B2 B1 B0 H),
    (∀ x, p.play a x = v.attempt (e x)) ∧ StageLaws w v (u : ℝ)

/-- **A shared paid record** (d), (g): replay above the stratum, the stage laws below. -/
def SharedRecord (p : Plan H Ω) (a : BitVec 256) (i : ℕ) (w : Width) (u : ℚ) : Prop :=
  ∃ (B3 B2 B1 B0 : Type) (_ : Fintype B3) (_ : Fintype B2) (_ : Fintype B1) (_ : Fintype B0)
    (_ : Nonempty B3) (_ : Nonempty B2) (_ : Nonempty B1) (_ : Nonempty B0)
    (e : Ω ≃ B3 × B2 × B1 × B0) (v : Visit4 B3 B2 B1 B0 H),
    (∀ x, p.play a x = v.attempt (e x)) ∧ Replayed physRedesign v i ∧ SharedLaws w v i (u : ℝ)

omit [Fintype Ω] in
theorem FreshRecord.visit {p : Plan H Ω} {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u)
    (h : FreshRecord p a w u) : FreshVisit physRedesign p a w u := by
  obtain ⟨B3, B2, B1, B0, _, _, _, _, _, _, _, _, e, v, play, laws⟩ := h
  exact ⟨B3, B2, B1, B0, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, e, v, play,
    laws.priced (by exact_mod_cast hu)⟩

omit [Fintype Ω] in
theorem SharedRecord.visit {p : Plan H Ω} {a : BitVec 256} {i : ℕ} {w : Width} {u : ℚ}
    (hu : 0 ≤ u) (h : SharedRecord p a i w u) : SharedVisit physRedesign p a i w u := by
  obtain ⟨B3, B2, B1, B0, _, _, _, _, _, _, _, _, e, v, play, rp, laws⟩ := h
  exact ⟨B3, B2, B1, B0, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, e, v, play, rp,
    laws.upTo (by exact_mod_cast hu)⟩

/-- **The redesign's run budget** from the concrete selector and the paid records. -/
theorem redesign_run [Nonempty Ω] (mark : Mark) (plans : ℕ → ℕ → H → Plan H Ω)
    (hist : ℕ → ℕ → H → History Place)
    (kind : ∀ n j h, (plans n j h).kind = Uniform2752.PhysSelect.kind mark (hist n j h))
    (len : ∀ n j h, (hist n j h).length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w, (plans n j h).kind a = .fresh w →
      FreshRecord (plans n j h) a w (physRedesign.Uq (j+1)))
    (hs : ∀ n j h, j < 26 → ∀ a i w, (plans n j h).kind a = .shared i w →
      SharedRecord (plans n j h) a i w (physRedesign.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * run (fun n j h => (plans n j h).frame) n 0 h ≤ R ^ (3349798:ℕ) := by
  have hP := physRedesign_valid
  have hu : ∀ j < 26, (0 : ℚ) ≤ physRedesign.Uq (j+1) := fun j hj =>
    zero_le_one.trans (hP.Uone (j+1) (by omega))
  have := Uniform2752.PhysPlan.remaining_of_visits hP plans
    (fun n j h _ => by
      have s := Uniform2752.PhysSelect.selector mark (hist n j h) (plans n j h) (kind n j h)
      rwa [len] at s)
    (fun n j h hj a w e => (hf n j h hj a w e).visit (hu j hj))
    (fun n j h hj a i w e => (hs n j h hj a i w e).visit (hu j hj)) n h
  rwa [show Alt131.BUDGET_SIGN - (physRedesign.S.ws.getD 0 (0,0,0,1,0)).1 = 3349798 from
    Uniform2752.Service.TariffRerun.Strict2752.first_row] at this

#print axioms owner_of_facts
#print axioms ht0_of_facts
#print axioms StageLaws.priced
#print axioms SharedLaws.upTo
#print axioms FreshRecord.visit
#print axioms SharedRecord.visit
#print axioms redesign_run

end
end Uniform2752.PhysStages
