import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Statement and proofs; built by the lead before landing.

New module (Handoff 5 of `docs/reduction/WarmTrim2752.md`, algebraic part): the lane recursion
`L`, its closed form `expand`, and the reindexed lane sum `lane_eq`. Upper endpoints are
inclusive (`range (n+1)`); `fall x r = x.descFactorial r`. No book, rate or guide imports.
The identities hold for all arguments; the interface hypotheses (`d+t ≤ N`, `h ≤ d`, `p ≤ N`,
`y ≤ s+p`) are kept on `expand` and `lane_eq` and not used. -/
set_option autoImplicit false

namespace WarmLanes2752
open Finset

/-- `L A t d h`: `t` pushes of the lane recursion from `A`. -/
def L (A : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, d, h => A d h
  | t + 1, d, h => L A t d h + (h + 1) * L A t (d + 1) (h + 1)

theorem expand_all (A : ℕ → ℕ → ℕ) (t : ℕ) : ∀ d h : ℕ,
    L A t d h = ∑ r ∈ range (t + 1), t.choose r * (h + r).descFactorial r * A (d + r) (h + r) := by
  induction t with
  | zero => intro d h; simp [L]
  | succ t ih =>
    intro d h
    set X : ℕ → ℕ := fun r => (h + r).descFactorial r * A (d + r) (h + r) with hX
    have hT : ∑ r ∈ range (t + 1 + 1), (t + 1).choose r * (h + r).descFactorial r *
        A (d + r) (h + r) = ∑ r ∈ range (t + 1 + 1), (t + 1).choose r * X r := by
      apply sum_congr rfl; intro r _; simp only [hX]; ring
    have h1 : L A t d h = ∑ r ∈ range (t + 1), t.choose r * X r := by
      rw [ih d h]; apply sum_congr rfl; intro r _; simp only [hX]; ring
    have h2 : (h + 1) * L A t (d + 1) (h + 1) = ∑ r ∈ range (t + 1), t.choose r * X (r + 1) := by
      rw [ih (d + 1) (h + 1), mul_sum]
      apply sum_congr rfl
      intro r _
      simp only [hX]
      rw [show h + (r + 1) = h + 1 + r by ring, show d + (r + 1) = d + 1 + r by ring,
        Nat.descFactorial_succ, show h + 1 + r - r = h + 1 by omega]
      ring
    have h3 : ∑ r ∈ range (t + 1), t.choose r * X r =
        ∑ r ∈ range (t + 1), t.choose (r + 1) * X (r + 1) + X 0 := by
      rw [sum_range_succ' (fun r => t.choose r * X r), sum_range_succ (fun r => t.choose (r + 1) * X (r + 1)),
        Nat.choose_succ_self, zero_mul, add_zero, Nat.choose_zero_right, one_mul]
    rw [L, hT, h1, h2, h3, sum_range_succ' (fun r => (t + 1).choose r * X r),
      Nat.choose_zero_right, one_mul]
    simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib]
    ring

/-- The closed form of the lane recursion. -/
theorem expand (A : ℕ → ℕ → ℕ) {N t d h : ℕ} (_hN : d + t ≤ N) (_hh : h ≤ d) :
    L A t d h = ∑ r ∈ range (t + 1), t.choose r * (h + r).descFactorial r * A (d + r) (h + r) :=
  expand_all A t d h

/-- The lane at total `p` and offset `y`. -/
def lane (A B : ℕ → ℕ → ℕ) (p y : ℕ) : ℕ :=
  ∑ t ∈ range (p + 1), ∑ j ∈ range (min y (p - t) + 1), L A t (p - t) j * B t (y - j)

theorem choose_fall (t r j : ℕ) :
    t.choose r * (j + r).descFactorial r = (j + r).choose r * t.descFactorial r := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  ring

theorem lane_eq_all (A B : ℕ → ℕ → ℕ) (p y : ℕ) :
    lane A B p y =
      ∑ a ∈ range (p + 1), ∑ r ∈ range (a + 1), ∑ j ∈ range (min y (a - r) + 1),
        (j + r).choose r * (p - a + r).descFactorial r * A a (j + r) * B (p - a + r) (y - j) := by
  unfold lane
  -- expand, distribute and put r outside j
  have e1 : ∀ t ∈ range (p + 1), (∑ j ∈ range (min y (p - t) + 1), L A t (p - t) j * B t (y - j)) =
      ∑ r ∈ range (t + 1), ∑ j ∈ range (min y (p - t) + 1),
        t.choose r * (j + r).descFactorial r * A (p - t + r) (j + r) * B t (y - j) := by
    intro t _
    simp only [expand_all, sum_mul]
    rw [sum_comm]
  rw [sum_congr rfl e1]
  conv_lhs => rw [sum_sigma']
  conv_rhs => rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨p - x.1 + x.2, x.2⟩) (fun x => ⟨p - x.1 + x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨t, r⟩ := x
    simp only [mem_coe, mem_sigma, mem_range] at hx ⊢
    omega
  · intro x hx
    obtain ⟨a, r⟩ := x
    simp only [mem_coe, mem_sigma, mem_range] at hx ⊢
    omega
  · intro x hx
    obtain ⟨t, r⟩ := x
    simp only [mem_coe, mem_sigma, mem_range] at hx
    exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · intro x hx
    obtain ⟨a, r⟩ := x
    simp only [mem_coe, mem_sigma, mem_range] at hx
    exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · intro x hx
    rw [mem_sigma, mem_range, mem_range] at hx
    obtain ⟨t, r⟩ := x
    simp only at hx ⊢
    rw [show p - (p - t + r) + r = t by omega, show p - t + r - r = p - t by omega]
    apply sum_congr rfl
    intro j _
    rw [choose_fall]

/-- The lane as a sum over the read entry `a`, the push count `r` and the offset `j`. -/
theorem lane_eq (A B : ℕ → ℕ → ℕ) {N s p y : ℕ} (_hp : p ≤ N) (_hy : y ≤ s + p) :
    lane A B p y =
      ∑ a ∈ range (p + 1), ∑ r ∈ range (a + 1), ∑ j ∈ range (min y (a - r) + 1),
        (j + r).choose r * (p - a + r).descFactorial r * A a (j + r) * B (p - a + r) (y - j) :=
  lane_eq_all A B p y

#print axioms expand
#print axioms lane_eq

end WarmLanes2752
