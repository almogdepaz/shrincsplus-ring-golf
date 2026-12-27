import Uniform2752OrdMixedPrice
import Uniform2754HighSourceOrderedEventOrdWindowModel

/-!
# The mixed price in `Replay.middle` (item 4)

`docs/reduction/Uniform2754WorkerThreeMixed.md`, end of Proof: "an upper bound u(c) for the
right side of (1) can replace the last comparison in `Replay.middle`. The original
`MarkerStep` with constant masses need not express these terms."

* `WindowRow.padKey`: the note's `B` at one target key, at the padded population used by
  `WindowRow.padded`: `c + (q − max(c,m))` for ordinary rows, `q − m` at a forbidden day. At
  overflow the population does not matter.
* `keyPrice_clip`: the book at `atCount` equals the book at `min 16 atCount`.
* `keyPrice_le_pad`: for a free history `s : Slots c`, the book at `s.n` is at most `padKey`,
  with `ρ ≥ 0` inside the target average (`pad_pointwise`, `s.away`, `s.front`).
* `WindowRow.MixedStep`: the mixed marker input. It is a finite family of terms with weights
  `λ ≥ 0`, histories `s_l`, target weights `ρ_l ≥ 0` and pays `pay_l` with
  `Pr(cell)·pay_l ≤ weight(cell)(Σ_a ρ_l(W,a)·evaluate)`, together with the numeric row check
  `Σ_l λ_l Σ_a targetMix(ρ_l·padKey) ≤ u`.
* `mixed_marker`: `MixedStep … u value → value ≤ u`.
* `Replay.MixedMarkers` / `Replay.middle_mixed`: `Replay.middle` with the mixed input, with the
  same `exitChecks` conclusion.

Named hypotheses: the fields of `MixedStep` (the physical pay bounds against the free
experiment, and the numeric row check), and `Checks` for the row's fees and tail. Joint
satisfiability: the empty family with `value = 0` gives a `MixedStep` at any `u ≥ 0`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

theorem keyPrice_clip (P : Plan) (k : Fin 3) (b : Fin 11) (n c : ℕ) (w : Days → ℚ) :
    P.keyPrice k b n c w = P.keyPrice k b n (min 16 c) w := by
  unfold Plan.keyPrice
  by_cases h : 16 ≤ c
  · rw [min_eq_left h]
    simp only [h, ite_true, le_refl]
  rw [min_eq_right (by omega : c ≤ 16)]

namespace WindowRow
variable (B : WindowRow) (k : Fin 3) (b : Fin 11) (q m : ℕ)

/-- The note's `B` at the padded population of `padded`. -/
def padKey (v : ℕ → ℚ) (a : Mark) (c : ℕ) (w : Days → ℚ) : ℚ :=
  (B.plan q v a).keyPrice k b (if B.phase = none then c + (q-max c m) else q-m) c w

/-- The mixed marker input at one boundary count `c`, with numeric row bound `u`. -/
def MixedStep (v : ℕ → ℚ) (c : ℕ) (u value : ℚ) : Prop :=
  ∃ (ι : Type) (L : Finset ι) (lam : ι → ℚ) (s : ι → B.Slots k b q m c)
    (ρ : ι → Mark → (Days → ℚ) → ℚ) (pay : ι → ℚ),
    (∀ l, 0 ≤ lam l) ∧ (∀ l a w, 0 ≤ ρ l a w) ∧
    value ≤ ∑ l ∈ L, lam l * pay l ∧
    (∀ l ∈ L, probability (jointCell k b (s l).z) * pay l ≤
      weight (jointCell k b (s l).z)
        (fun w => ∑ a, ρ l a (targetKey b (readWord b w.1)) * evaluate k b (B.plan q v a) w)) ∧
    ∑ l ∈ L, lam l * ∑ a, targetMix (targetKey b) (fun w => ρ l a w * B.padKey k b q m v a c w) ≤ u

variable {B k b q m}

theorem keyPrice_le_pad {v : ℕ → ℚ} {c : ℕ} (s : B.Slots k b q m c)
    (hf : ∀ i, 0 ≤ B.fee i ∧ B.fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ v i)
    (hm : ∀ i < 16, v i ≤ v (i+1)) (a : Mark) (ρ : (Days → ℚ) → ℚ) (hρ : ∀ w, 0 ≤ ρ w) :
    targetMix (targetKey b) (fun w => ρ w * (B.plan q v a).keyPrice k b s.n (atCount k (4*b.val) s.z) w) ≤
      targetMix (targetKey b) (fun w => ρ w * B.padKey k b q m v a c w) := by
  rw [←avg_targets,←avg_targets]
  apply avgMono
  intro u
  apply mul_le_mul_of_nonneg_left _ (hρ _)
  have hc := s.count
  unfold clipped at hc
  rw [keyPrice_clip, hc]
  unfold padKey Plan.keyPrice
  by_cases h16 : 16 ≤ c
  · simp only [h16, ite_true, le_refl]
  simp only [h16, ite_false]
  by_cases hph : B.phase = none
  · simp only [hph, ite_true]
    unfold Plan.factor
    simp only [plan, hph, one_mul]
    rw [show c + (q - max c m) - c = q - max c m by omega]
    exact pad_pointwise k b a.1 B.fee v a.2.val hf hn hm c _ _ s.away u
  · simp only [hph, ite_false]
    rw [s.front hph]

theorem mixed_marker {v : ℕ → ℚ} {c : ℕ} {u value : ℚ}
    (hf : ∀ i, 0 ≤ B.fee i ∧ B.fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ v i)
    (hm : ∀ i < 16, v i ≤ v (i+1))
    (he : B.MixedStep k b q m v c u value) : value ≤ u := by
  obtain ⟨ι, L, lam, s, ρ, pay, hlam, hρ, hv, hpay, hu⟩ := he
  refine hv.trans (le_trans ?_ hu)
  apply sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left _ (hlam l)
  have mk := marks_rho k b univ (s l).z (fun a => B.plan q v a)
    (fun a _ => ⟨(s l).size, hf, hn, hm⟩) (ρ l) (hρ l)
  have hp := (hpay l hl).trans mk
  have pay_le := le_of_mul_le_mul_left hp (s l).positive
  refine pay_le.trans (sum_le_sum fun a _ => ?_)
  exact keyPrice_le_pad (s l) hf hn hm a (ρ l a) (hρ l a)

#print axioms keyPrice_clip
#print axioms keyPrice_le_pad
#print axioms mixed_marker
end WindowRow

namespace Replay
variable (T : Replay) (k : Fin 3) (q m : ℕ)

/-- `Markers` with the mixed input in place of `MarkerStep`. -/
def MixedMarkers (G : ℕ → Population q → ℚ) : Prop :=
  ∀ b : Fin 11, T.first ≤ b.val → b.val < T.stop →
    exitChecks k q T.V (b.val+1) (G (b.val+1)) →
    ∀ z : Population q, ∃ value : ℚ,
      weight (exitCell k b.val z) (G b.val) ≤ probability (exitCell k b.val z) * value ∧
      (T.row b).MixedStep k b q m (T.V (b.val+1)) (clipped k (4*b.val) z)
        (T.V b.val (clipped k (4*b.val) z)) value

theorem middle_mixed (h : T.Checks k q m)
    (G : ℕ → Population q → ℚ) (hm : T.MixedMarkers k q m G)
    (b : Fin 11) (hl : T.first ≤ b.val) (hr : b.val < T.stop)
    (hg : exitChecks k q T.V (b.val+1) (G (b.val+1))) :
    exitChecks k q T.V b.val (G b.val) := by
  intro z
  obtain ⟨value,hz,hv⟩ := hm b hl hr hg z
  rw [weight_const]
  apply hz.trans
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  have c := h.middleRows b hl hr
  exact WindowRow.mixed_marker c.fees c.nn c.mono hv

#print axioms middle_mixed
end Replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
