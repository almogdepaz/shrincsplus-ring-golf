import WarmLanes2752
import WarmDigits2752
import WarmFactor2752

/-! Statement and proofs; built by the lead before landing.

New module (Handoff 5 of `docs/reduction/WarmTrim2752.md`, packed part), on `WarmFactor2752`
of `bramcohen/w9-warm-carry` at f09c549faa.

* `lane_fee`: a lane is a `WarmFactor2752.fee`, with `j` extended to `a-r` by a summand that is
  zero above `y`.
* `lane_le`: for `p ≤ 28` and inputs at most `2^170`, a lane is at most `WarmFactor2752.limit`.
* `dot`: for fee lanes `P` and a reversed dual `Q` with `d+1 ≤ 1653000`, the digit `d` at stride
  640 of the packed product, times the restored `2^shift`, is the dot product times `2^shift`. -/
set_option autoImplicit false

namespace WarmLanes2752
open Finset Polynomial

theorem lane_fee (A B : ℕ → ℕ → ℕ) (p y : ℕ) :
    lane A B p y = WarmFactor2752.fee p
      (fun a r i => if i ≤ y then A a (i + r) * B (p - a + r) (y - i) else 0) := by
  rw [lane_eq_all, WarmFactor2752.fee]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro r _
  symm
  rw [← sum_subset (show range (min y (a - r) + 1) ⊆ range (a - r + 1) from
      range_mono (by omega))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [if_pos (by omega), add_comm r j]
    ring
  · intro j hj hn
    rw [mem_range] at hj hn
    rw [if_neg (by omega), mul_zero]

theorem lane_le (A B : ℕ → ℕ → ℕ) {p : ℕ} (y : ℕ) (hp : p ≤ 28)
    (hA : ∀ a h, A a h ≤ 2 ^ 170) (hB : ∀ t i, B t i ≤ 2 ^ 170) :
    lane A B p y ≤ WarmFactor2752.limit := by
  rw [lane_fee]
  apply WarmFactor2752.fee_le p hp
  intro a _ r _ i _
  split
  · calc A a (i + r) * B (p - a + r) (y - i) ≤ 2 ^ 170 * 2 ^ 170 := Nat.mul_le_mul (hA _ _) (hB _ _)
      _ = 2 ^ 340 := by rw [← pow_add]
  · exact Nat.zero_le _

/-- The packed dot with a single restored shift. -/
theorem dot (d shift : ℕ) (P Q : ℕ[X]) (hd : d + 1 ≤ 1653000)
    (hP : ∀ i ≤ d, P.coeff i ≤ WarmFactor2752.limit) (hQ : ∀ i ≤ d, Q.coeff i ≤ 2 ^ 170) :
    WarmDigits2752.digit (P.eval (2 ^ 640) * Q.eval (2 ^ 640)) 640 d * 2 ^ shift =
      (∑ i ∈ range (d + 1), P.coeff i * Q.coeff (d - i)) * 2 ^ shift := by
  have h := WarmFactor2752.middle d shift P Q hd hP hQ
  rw [Nat.shiftLeft_eq] at h
  exact h

/-- The packed dot when every coefficient of `P` is a lane of inputs at most `2^170`. -/
theorem dot_lanes (d shift : ℕ) (P Q : ℕ[X]) (hd : d + 1 ≤ 1653000)
    (hP : ∀ i ≤ d, ∃ (A B : ℕ → ℕ → ℕ) (p y : ℕ), p ≤ 28 ∧ (∀ a h, A a h ≤ 2 ^ 170) ∧
      (∀ t j, B t j ≤ 2 ^ 170) ∧ P.coeff i = lane A B p y)
    (hQ : ∀ i ≤ d, Q.coeff i ≤ 2 ^ 170) :
    WarmDigits2752.digit (P.eval (2 ^ 640) * Q.eval (2 ^ 640)) 640 d * 2 ^ shift =
      (∑ i ∈ range (d + 1), P.coeff i * Q.coeff (d - i)) * 2 ^ shift :=
  dot d shift P Q hd (fun i hi => by
    obtain ⟨A, B, p, y, hp, hA, hB, e⟩ := hP i hi
    rw [e]; exact lane_le A B y hp hA hB) hQ

#print axioms lane_fee
#print axioms lane_le
#print axioms dot
#print axioms dot_lanes

end WarmLanes2752
