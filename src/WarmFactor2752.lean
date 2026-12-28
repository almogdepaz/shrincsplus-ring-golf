import WarmCarry2752
import Mathlib.Data.Nat.Choose.Sum

namespace WarmFactor2752
open Finset Polynomial

def limit : ℕ := 29 * (29 * (2 * (28 : ℕ).factorial * 2^340))

theorem count_le (d : ℕ) : d+1 ≤ 2 * d.factorial := by
  cases d with
  | zero => decide
  | succ d =>
    rw [Nat.factorial_succ]
    have h := Nat.mul_le_mul_left (d+1) (show 1 ≤ d.factorial from Nat.factorial_pos _)
    rw [Nat.mul_one] at h
    omega

theorem block (p a r : ℕ) (ha : a ≤ p) (hr : r ≤ a) (f : ℕ → ℕ)
    (hf : ∀ i ≤ a-r, f i ≤ 2^340) :
    (∑ i ∈ range (a-r+1), (r+i).choose r * (p-a+r).descFactorial r * f i) ≤
      2 * p.factorial * 2^340 := by
  have hd : a-r ≤ p := by omega
  have hdesc : (p-a+r).descFactorial r ≤ (p-(a-r)).factorial := by
    have l : r ≤ p-a+r := by omega
    rw [show p-(a-r) = p-a+r by omega, ← Nat.factorial_mul_descFactorial l]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.factorial_pos _)
  calc
    _ ≤ ∑ _i ∈ range (a-r+1), p.choose (a-r) * (p-(a-r)).factorial * 2^340 := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hch : (r+i).choose r ≤ p.choose (a-r) := by
        apply le_trans (Nat.choose_le_choose r (by omega : r+i ≤ a))
        rw [← Nat.choose_symm hr]
        exact Nat.choose_le_choose _ ha
      exact Nat.mul_le_mul (Nat.mul_le_mul hch hdesc) (hf i (by omega))
    _ = (a-r+1) * (p.choose (a-r) * (p-(a-r)).factorial * 2^340) := by simp
    _ ≤ (2 * (a-r).factorial) * (p.choose (a-r) * (p-(a-r)).factorial * 2^340) :=
      Nat.mul_le_mul_right _ (count_le _)
    _ = 2 * p.factorial * 2^340 := by
      rw [← Nat.choose_mul_factorial_mul_factorial hd]
      ac_rfl

def fee (p : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :=
  ∑ a ∈ range (p+1), ∑ r ∈ range (a+1), ∑ i ∈ range (a-r+1),
    (r+i).choose r * (p-a+r).descFactorial r * f a r i

theorem fee_le (p : ℕ) (hp : p ≤ 28) (f : ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ a ≤ p, ∀ r ≤ a, ∀ i ≤ a-r, f a r i ≤ 2^340) :
    fee p f ≤ limit := by
  unfold fee limit
  calc
    _ ≤ ∑ _a ∈ range (p+1), 29 * (2 * (28 : ℕ).factorial * 2^340) := by
      apply sum_le_sum
      intro a ha
      have ha' : a ≤ p := Nat.le_of_lt_succ (mem_range.mp ha)
      calc
        _ ≤ ∑ _r ∈ range (a+1), 2 * p.factorial * 2^340 := by
          apply sum_le_sum
          intro r hr
          have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
          exact block p a r ha' hr' (f a r) (hf a ha' r hr')
        _ = (a+1) * (2 * p.factorial * 2^340) := by simp
        _ ≤ _ := Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.factorial_le hp)))
    _ = (p+1) * (29 * (2 * (28 : ℕ).factorial * 2^340)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem capacity : 1653000 * (limit * 2^170) < 2^640 := by decide +kernel

theorem middle (d shift : ℕ) (P Q : ℕ[X]) (hd : d+1 ≤ 1653000)
    (ha : ∀ i ≤ d, P.coeff i ≤ limit)
    (hb : ∀ i ≤ d, Q.coeff i ≤ 2^170) :
    (((P.eval (2^640) * Q.eval (2^640)) >>> (640*d)) % (1 <<< 640)) <<< shift =
      (∑ i ∈ range (d+1), P.coeff i * Q.coeff (d-i)) * 2^shift := by
  have fit := lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) capacity
  rw [Nat.shiftRight_eq_div_pow, pow_mul, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
    WarmCarry2752.dot _ _ _ _ P Q ha hb fit]

end WarmFactor2752
