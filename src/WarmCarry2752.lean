import Alias29Radix
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff

namespace WarmCarry2752
open Finset Polynomial Alias29.Radix

theorem readPrefix (R n d : ℕ) (a : ℕ → ℕ) (hr : 0 < R) (hd : d < n)
    (ha : ∀ i ≤ d, a i < R) : encode R n a / R^d % R = a d := by
  induction n generalizing d a with
  | zero => omega
  | succ n ih =>
    have head : encode R (n+1) a = a 0 + R * encode R n (fun i => a (i+1)) := by
      unfold encode
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, mul_one, pow_succ]
      exact congrArg (a 0 + ·) (sum_congr rfl fun _ _ => by ring)
    have h := ha 0 (Nat.zero_le _)
    rw [head]
    cases d with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    | succ d =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_of_lt h, zero_add]
      exact ih d (fun i => a (i+1)) (by omega) (fun i hi => ha _ (by omega))

theorem digit (R d : ℕ) (P : ℕ[X]) (hr : 0 < R)
    (h : ∀ i ≤ d, P.coeff i < R) : P.eval R / R^d % R = P.coeff d := by
  let n := P.natDegree+d+1
  have hn : P.natDegree < n := by unfold n; omega
  rw [eval_eq_sum_range' hn]
  exact readPrefix R n d P.coeff hr (by unfold n; omega) h

theorem dot (R d A B : ℕ) (P Q : ℕ[X])
    (ha : ∀ i ≤ d, P.coeff i ≤ A) (hb : ∀ i ≤ d, Q.coeff i ≤ B)
    (fit : (d+1)*(A*B) < R) :
    P.eval R * Q.eval R / R^d % R =
      ∑ i ∈ range (d+1), P.coeff i * Q.coeff (d-i) := by
  have small : ∀ t ≤ d, (P*Q).coeff t < R := by
    intro t ht
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply lt_of_le_of_lt _ fit
    calc
      _ ≤ ∑ _i ∈ range (t+1), A*B := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact Nat.mul_le_mul (ha i (by omega)) (hb (t-i) (by omega))
      _ = (t+1)*(A*B) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [← eval_mul, digit R d (P*Q) (by omega) small, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

def K : ℕ := 2254367050703752429882853618980

theorem capacity : 1653000 * ((K * 2^340) * 2^170) < 2^640 := by decide +kernel

theorem middle (d shift : ℕ) (P Q : ℕ[X]) (hd : d+1 ≤ 1653000)
    (ha : ∀ i ≤ d, P.coeff i ≤ K * 2^340)
    (hb : ∀ i ≤ d, Q.coeff i ≤ 2^170) :
    (((P.eval (2^640) * Q.eval (2^640)) >>> (640*d)) % (1 <<< 640)) <<< shift =
      (∑ i ∈ range (d+1), P.coeff i * Q.coeff (d-i)) * 2^shift := by
  have fit := lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) capacity
  rw [Nat.shiftRight_eq_div_pow, pow_mul, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
    dot _ _ _ _ P Q ha hb fit]

end WarmCarry2752
