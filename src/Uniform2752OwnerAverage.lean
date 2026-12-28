import Uniform2752OwnerCoupling

/-!
The fresh owner stage when the later continuations are bounded only in conditional mean
(docs/reduction/FSOwnerCoupling2752.md, end of section 5). The outcome space is split as
`A × B`, owner coordinates `A` and the rest `B`. The owner run, its physical calls and its failure
depend on `A` only; the success and retry continuations may depend on both, with means over `B`
at most `s` and `u` for every owner outcome.

* `stage_avg`: averaging the continuations over `B` first gives the stage with `s` and `u`.
* `Plan.StartAvg`, `Plan.start_le_avg`: a fresh plan attempt whose outcome space is in bijection
  with `A × B`, with a coupling on `A` and these continuations, costs at most `z w.row * fresh u`.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerAverage
open ShrincsGolfCandidate.Match Finset BigOperators
open Uniform2754.Calls (R rate_one Width)
open Uniform2752.StrictCalls (S upper)
open Uniform2752.StrictGate (SRequest)
open Uniform2752.OwnerCoupling (Coupling)
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

/-- **Conditional averaging of the continuations.** -/
theorem stage_avg {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (calls : A → ℕ) (f : A → Bool) (succ ret : A × B → ℝ) {s u : ℝ}
    (hs : ∀ a, (𝔼 b, succ (a, b)) ≤ s) (hr : ∀ a, (𝔼 b, ret (a, b)) ≤ u) :
    (𝔼 x : A × B, if f x.1 then R ^ (calls x.1 + Alt131.sibC 0) * ret x
      else R ^ calls x.1 * succ x) ≤
      𝔼 a, if f a then R ^ (calls a + Alt131.sibC 0) * u else R ^ calls a * s := by
  rw [ex_prod]
  refine Finset.expect_le_expect fun a _ => ?_
  have r : 0 ≤ R := zero_le_one.trans rate_one
  by_cases h : f a = true
  · simp only [h, if_true]
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (hr a) (pow_nonneg r _)
  · simp only [h, Bool.false_eq_true, if_false]
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (hs a) (pow_nonneg r _)

section plan
open Uniform2754.Calls.Wire (Table)
open Uniform2752.DigestStep (Plan)
variable {H Ω : Type} [Fintype Ω] (p : Plan H (Table × Ω))

/-- A fresh attempt with owner coordinates `A`, the rest `B`, and continuations bounded in
conditional mean. -/
def Plan.StartAvg (a : BitVec 256) (w : Width) (u : ℚ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty B) (e : Table × Ω ≃ A × B)
    (r : SRequest) (c : Coupling r w A) (succ ret : A × B → ℝ) (s : ℝ),
    0 ≤ s ∧ s ≤ (upper u : ℝ) ∧
    (∀ o, (𝔼 b, succ (o, b)) ≤ s) ∧ (∀ o, (𝔼 b, ret (o, b)) ≤ (u : ℝ)) ∧
    ∀ x, (p.play a x).pay (fun _ => u) ≤
      if c.failed (e x).1 then R ^ ((c.run (e x).1).physical + Alt131.sibC 0) * ret (e x)
      else R ^ (c.run (e x).1).physical * succ (e x)

theorem Plan.start_le_avg {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u)
    (b : Plan.StartAvg p a w u) : p.cost u a ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  obtain ⟨A, B, _, _, _, e, r, c, succ, ret, s, hs, hsu, hms, hmr, h⟩ := b
  let g : A × B → ℝ := fun y =>
    if c.failed y.1 then R ^ ((c.run y.1).physical + Alt131.sibC 0) * ret y
    else R ^ (c.run y.1).physical * succ y
  calc
    p.cost u a ≤ 𝔼 x, g (e x) := Finset.expect_le_expect fun x _ => h x
    _ = 𝔼 y, g y := ex_equiv e g
    _ ≤ _ := stage_avg (fun o => (c.run o).physical) c.failed succ ret hms hmr
    _ ≤ _ := c.charge hs hsu hu
end plan

#print axioms stage_avg
#print axioms Plan.start_le_avg

end
end Uniform2752.OwnerAverage
