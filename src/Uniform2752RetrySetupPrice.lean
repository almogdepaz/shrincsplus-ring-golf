import FreshRetry2752
import Uniform2752DigestCensus

/-!
# Closed-form steps of the setup and cutoff note (item 17d)

Transcribes the algebraic steps of `docs/reduction/Uniform2754WorkerThreeRetrySetup.md`.

* `retry_chain`, the second inequality of §4 (2): for `0 ≤ S`, `Pr(A) ≤ acceptance` and
  `Pr(U) ≤ j · reuse`,
  `S · Pr(A) + (1 − S) · Pr(U) + Δ ≤ S · acceptance + j · reuse + Δ`.
* `allowance`, the §4 allowance: if `Δ ≤ (4578 + 9410 j) / 10^21`, then
  `sumShare · acceptance + j · reuse + Δ ≤ FreshRetry.ceiling j`. The two integer parts are
  kernel checks: `share_gap` for `(1320465/10^11 − acceptance) · sumShare` and `reuse_gap` for
  `683/10^16 − reuse`, both in units of `10^−21`.
* `retry_ceiling` composes the two at `S = sumShare`.
* `issue_price`, §5 (3): from `f ≤ p`, `p − q ≤ c`, `f ≤ (f − c) z` and `1 ≤ z`,
  `p ≤ (p − c) z` and `(p − c) z ≤ q z`.

The first inequality of (2), `Pr(retry) ≤ S·Pr(A) + (1−S)·Pr(U) + Δ`, is the note's
probabilistic step, conditional on the fresh row comparison. It is not stated here.
Hypotheses, satisfiable together: `S = 0`, `Pr(A) = Pr(U) = 0`, `Δ = 0`, `j = 0`, and
`f = p = q = c = 0`, `z = 1`.
-/
set_option autoImplicit false

namespace Uniform2752.FreshRetry

theorem share_gap :
    sumShare * Digest.acceptance + 4578 / 10^21 ≤ 1320465 / 10^11 * sumShare := by
  decide +kernel

theorem reuse_gap : Digest.reuse + 9410 / 10^21 ≤ (683 / 10^16 : ℚ) := by
  decide +kernel

/-- §4 (2), second inequality. -/
theorem retry_chain (S pA pU acc reu Δ : ℚ) (j : ℕ) (hS0 : 0 ≤ S)
    (hA : pA ≤ acc) (hU : pU ≤ j * reu) (hU0 : 0 ≤ pU) :
    S * pA + (1 - S) * pU + Δ ≤ S * acc + j * reu + Δ := by
  have h1 : S * pA ≤ S * acc := mul_le_mul_of_nonneg_left hA hS0
  have h2 : (1 - S) * pU ≤ pU := by nlinarith
  linarith

/-- The §4 allowance against `FreshRetry.ceiling`. -/
theorem allowance (j : ℕ) (Δ : ℚ) (hΔ : Δ ≤ (4578 + 9410 * j) / 10^21) :
    sumShare * Digest.acceptance + j * Digest.reuse + Δ ≤ ceiling j := by
  unfold ceiling
  have a := share_gap
  have b := reuse_gap
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have c : (j : ℚ) * Digest.reuse + j * (9410 / 10^21) ≤ j * (683 / 10^16) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left b hj
  have e : (4578 + 9410 * (j : ℚ)) / 10^21 = 4578 / 10^21 + j * (9410 / 10^21) := by ring
  rw [e] at hΔ
  linarith

/-- (2) at `S = sumShare`, ending at `FreshRetry.ceiling`. -/
theorem retry_ceiling (pA pU Δ : ℚ) (j : ℕ) (hA : pA ≤ Digest.acceptance)
    (hU : pU ≤ j * Digest.reuse) (hU0 : 0 ≤ pU) (hΔ : Δ ≤ (4578 + 9410 * j) / 10^21) :
    sumShare * pA + (1 - sumShare) * pU + Δ ≤ ceiling j := by
  have hs := sumShare_bounds
  exact (retry_chain sumShare pA pU _ _ Δ j hs.1 hA hU hU0).trans (allowance j Δ hΔ)

/-- §5 (3): `p ≤ (p − c) z ≤ q z`. -/
theorem issue_price (f p q c z : ℚ) (hf : f ≤ p) (hc : p - q ≤ c) (hz : f ≤ (f - c) * z)
    (hz1 : 1 ≤ z) : p ≤ (p - c) * z ∧ (p - c) * z ≤ q * z := by
  constructor
  · nlinarith
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

#print axioms share_gap
#print axioms reuse_gap
#print axioms retry_chain
#print axioms allowance
#print axioms retry_ceiling
#print axioms issue_price

end Uniform2752.FreshRetry
