import Uniform2754FinalOuter

/-!
# `mixed_horizon` made parametric (CHECKLIST 2.4.2, "Make the statement parametric")

`Final2754.mixed_horizon` (`Uniform2754FinalOuter`:49) bounds the actual win at horizon `Q` by
`Q · 2^-127` from the per-key pay classes (strong, weak-but-usable, unusable), the key laws and the
outer bridge. Its body uses the 2,754 thresholds only through `strong`, `usable`, `Laws` (via
`Refined.blend`) and the literal constants. This module states it with all of those as arguments:

* `blendP`: `Refined.blend` for arbitrary predicates `strong usable : F → Prop` on a failure profile
  `a : K → F`, with the two masses as hypotheses `Pr[¬strong] ≤ m`, `Pr[¬usable] ≤ e`; conclusion
  `E[pay] ≤ (1 + 3m)·x + e`. The proof is `Refined.blend`'s.
* `mixed_horizonP`: allowance `A`, masses `m e`, bias `β`, per-action `π`, bridge constant `δ` and
  per-query target `t` as arguments, with the horizon inequality
  `δ + β·((1+3m)·A(Q-2) + e + (Q-2)·π) ≤ Q·t` as the hypothesis `hor`.
* `mixed_horizon_inst`: the 2,754 statement recovered from `mixed_horizonP` at
  `m = massBound`, `e = 2^-160`, `A = allowanceAt`, `β = biasFactor`, `π = perAction`,
  `δ = 2^-132`, `t = 2^-127` (`strongRatio`, `usableMass`, `horizon`), as a faithfulness check.

Hypotheses are jointly satisfiable: `mixed_horizon_inst` instantiates every one of them on `main`'s
2,754 data. The 2,752 thresholds enter as new `strong`, `usable`, masses and `hor`; no new math.
-/

namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail Alt131.Bucket

namespace FinalParam
set_option autoImplicit false

section
variable {K F : Type} (keys : ProbComp K) (a : K → F) (strong usable : F → Prop)
  (pay : K → ℝ≥0∞)

/-- `Refined.blend` for arbitrary pay classes, with the masses as hypotheses. -/
theorem blendP (m e : ℚ) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hs : Pr[fun k => ¬strong (a k) | keys] ≤ ENNReal.ofReal (m:ℝ))
    (hu : Pr[fun k => ¬usable (a k) | keys] ≤ ENNReal.ofReal (e:ℝ))
    (x : ℚ) (hx : 0 ≤ x)
    (main : ∀ k, strong (a k) → pay k ≤ ENNReal.ofReal (x:ℝ))
    (weak : ∀ k, ¬strong (a k) → usable (a k) → pay k ≤ ENNReal.ofReal ((3*x:ℚ):ℝ))
    (bad : ∀ k, ¬usable (a k) → pay k ≤ 1) :
    expectedValue keys pay ≤ ENNReal.ofReal (((1+3*m)*x+e:ℚ):ℝ) := by
  let w := ENNReal.ofReal ((3*x:ℚ):ℝ)
  have point (k : K) : pay k ≤ ENNReal.ofReal (x:ℝ) + ind (¬strong (a k))*w +
      ind (¬usable (a k)) := by
    by_cases h : strong (a k)
    · exact (main k h).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
    by_cases u : usable (a k)
    · rw [ind_of h,one_mul]
      exact (weak k h u).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
    rw [ind_of u]
    exact (bad k u).trans (le_add_left le_rfl)
  have ev := expectedValue_mono_of_support (mx:=keys) (fun k _ => point k)
  rw [expectedValue_add,expectedValue_add,ev_const,expectedValue_mul_const,
    ←probEvent_eq_ev_ind,←probEvent_eq_ev_ind] at ev
  refine ev.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs
    (show 0 ≤ w from bot_le))) hu).trans ?_)
  unfold w
  rw [← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hm),←Rat.cast_mul,
    ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr hx) (Rat.cast_nonneg.mpr (by positivity)),←Rat.cast_add,
    ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr he),←Rat.cast_add]
  exact le_of_eq (by congr 2; ring)

/-- `mixed_horizon` with the thresholds, masses and constants as arguments. -/
theorem mixed_horizonP (Q : ℕ) (A : ℕ → ℚ) (m e β π δ t : ℚ)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hA : 0 ≤ A (Q-2)) (hβ : 0 ≤ β) (hπ : 0 ≤ π) (hδ : 0 ≤ δ)
    (hs : Pr[fun k => ¬strong (a k) | keys] ≤ ENNReal.ofReal (m:ℝ))
    (hu : Pr[fun k => ¬usable (a k) | keys] ≤ ENNReal.ofReal (e:ℝ))
    (hor : δ + β*((1+3*m)*A (Q-2) + e + ((Q-2:ℕ):ℚ)*π) ≤ Q*t)
    (main : ∀ k, strong (a k) → pay k ≤ ENNReal.ofReal (A (Q-2):ℝ))
    (weak : ∀ k, ¬strong (a k) → usable (a k) → pay k ≤ ENNReal.ofReal ((3*A (Q-2):ℚ):ℝ))
    (bad : ∀ k, ¬usable (a k) → pay k ≤ 1)
    (actual : ℝ≥0∞)
    (bridge : actual ≤ ENNReal.ofReal (δ:ℝ) + ENNReal.ofReal (β:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*π):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*t):ℝ) := by
  have tb := blendP keys a strong usable pay m e hm he hs hu _ hA main weak bad
  refine bridge.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add tb le_rfl) (by exact bot_le))).trans ?_)
  have z := ENNReal.ofReal_le_ofReal (Rat.cast_le (K:=ℝ) |>.mpr hor)
  have hq : (0:ℚ) ≤ ((Q-2:ℕ):ℚ)*π := mul_nonneg (Nat.cast_nonneg _) hπ
  have hb : (0:ℚ) ≤ (1+3*m)*A (Q-2) + e := by positivity
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr hδ) (by positivity),
    ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hβ),
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr hb) (Rat.cast_nonneg.mpr hq)] at z
  simpa only [Rat.cast_mul, Rat.cast_natCast] using z

end

/-- Faithfulness: the 2,754 `mixed_horizon` from `mixed_horizonP`. -/
theorem mixed_horizon_inst {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ)
    (low : 3 ≤ Q) (law : Laws keys fail)
    (main : ∀ k, strong (fail k) → pay k ≤ ENNReal.ofReal (allowanceAt (Q-2):ℝ))
    (weak : ∀ k, ¬strong (fail k) → usable (fail k) →
      pay k ≤ ENNReal.ofReal ((3*allowanceAt (Q-2):ℚ):ℝ))
    (bad : ∀ k, ¬usable (fail k) → pay k ≤ 1)
    (actual : ℝ≥0∞)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have hor := Final2754.horizon Q low
  have hr : Refined.reducedTier = 1 + 3*Refined.massBound := rfl
  rw [hr] at hor
  have hu : Pr[fun k => ¬usable (fail k) | keys] ≤ ENNReal.ofReal (((1:ℚ)/2^160:ℚ):ℝ) := by
    have h := usableMass keys fail law
    unfold eps at h
    exact h
  have hor' : (1/2^132:ℚ) + biasFactor*((1+3*Refined.massBound)*allowanceAt (Q-2) + 1/2^160 +
      ((Q-2:ℕ):ℚ)*Final2754.perAction) ≤ Q*(1/2^127) := by linarith only [hor]
  have key := mixed_horizonP keys fail strong usable pay Q allowanceAt Refined.massBound (1/2^160)
    biasFactor Final2754.perAction (1/2^132) (1/2^127)
    (by decide +kernel) (by positivity) (allowancePos (Q-2)) (by decide +kernel)
    (by decide +kernel) (by positivity) (Refined.strongRatio keys fail law) hu hor' main weak bad
    actual bridge
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using key

#print axioms blendP
#print axioms mixed_horizonP
#print axioms mixed_horizon_inst
end FinalParam
end
end Short2755.Primary.RootGame.Alias29.External
