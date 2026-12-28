import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). The integer quotient lemmas of the three-grid brief **PriceCheck**
(`docs/reduction/ThreeGridLeanPlan.md`, "Suffix and numerical proofs"; "Start ... the integer
quotient lemmas independently"). They are the arithmetic facts behind the integer evaluator
`roll` of `docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py` and the rounding rules of
`docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §5.

* Accepted quotients: `ceilDiv p d = (p+d-1)/d` (the script's `(val + den - 1) // den`). For
  `d > 0`, `p ≤ ceilDiv p d * d` (`le_ceilDiv_mul`), so `(p:ℚ)/d ≤ ceilDiv p d`
  (`div_le_ceilDiv`). An accepted quotient `c` with `p ≤ c*d` satisfies `(p:ℚ)/d ≤ c` (`accepted`).
  `ceilDiv` is the least accepted quotient (`ceilDiv_le_of_mul`), is monotone (`ceilDiv_mono`) and
  subadditive (`ceilDiv_add_le`).
* Mesh rounding of a nonnegative rational: `x ≤ ⌈x*S⌉₊ / S` for `S > 0` (`meshUp`), with
  `S = 2^240` in the scripts. Rounding a sum once is no larger than summing rounded parts
  (`ceil_sum_le`, for the restart parts and the final tick ceiling).
* Natural shifts: `(x <<< (N-e)) / 2^N = x / 2^e` for `e ≤ N` (`shiftEq`). With `N = 11H` and
  `e = 9t + 2d + rest` this is the script's `amount * 3^d << shift`, where
  `shift = 11H - 9t - 2d - rest`. `rollExponent` gives `9t + 2d + rest ≤ 11H` from `t ≤ H`, using
  `powers`' exponent bound `2d + rest ≤ 2t` and `d ≤ t` (`powersBound`, needs `v ≤ t + r`).
* Clearing a common denominator: if `den ∣ scale`, then `num * (scale/den)` over `scale` is
  `num/den` (`scaleClear`), the script's `mass.numerator * (scale // mass.denominator)`.

All statements are unconditional apart from the displayed positivity, divisibility and
range hypotheses, which hold at the script's parameters.
-/

namespace Uniform2754.ChainThree.Quotient
open Finset

/-- Ceiling division, the script's `(p + d - 1) // d`. -/
def ceilDiv (p d : ℕ) : ℕ := (p + d - 1) / d

variable {p q c d : ℕ}

theorem le_ceilDiv_mul (hd : 0 < d) : p ≤ ceilDiv p d * d := by
  unfold ceilDiv
  have h1 := Nat.lt_mul_div_succ (p + d - 1) hd
  rw [Nat.mul_succ,Nat.mul_comm] at h1
  generalize (p + d - 1) / d = k at *
  omega

theorem ceilDiv_mul_lt (hd : 0 < d) : ceilDiv p d * d < p + d := by
  unfold ceilDiv
  have := Nat.div_mul_le_self (p + d - 1) d
  omega

/-- The least accepted quotient. -/
theorem ceilDiv_le_of_mul (hd : 0 < d) (h : p ≤ c * d) : ceilDiv p d ≤ c := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  rw [Nat.mul_comm] at h
  omega

theorem ceilDiv_mono (h : p ≤ q) : ceilDiv p d ≤ ceilDiv q d :=
  Nat.div_le_div_right (by omega)

theorem ceilDiv_add_le (hd : 0 < d) : ceilDiv (p + q) d ≤ ceilDiv p d + ceilDiv q d := by
  apply ceilDiv_le_of_mul hd
  have a := le_ceilDiv_mul (p := p) hd
  have b := le_ceilDiv_mul (p := q) hd
  rw [Nat.add_mul]; omega

/-- An accepted quotient `c` (`p ≤ c*d`, `d > 0`) bounds the rational quotient. -/
theorem accepted (hd : 0 < d) (h : p ≤ c * d) : (p:ℚ) / d ≤ c := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast h

theorem div_le_ceilDiv (hd : 0 < d) : (p:ℚ) / d ≤ ceilDiv p d :=
  accepted hd (le_ceilDiv_mul hd)

/-- Mesh rounding up of a nonnegative rational. -/
theorem meshUp {S : ℕ} (hS : 0 < S) (x : ℚ) : x ≤ (⌈x * S⌉₊ : ℚ) / S := by
  rw [le_div_iff₀ (by exact_mod_cast hS)]
  exact Nat.le_ceil _

/-- Rounding a sum of nonnegative parts once is no larger than summing the rounded parts. -/
theorem ceil_sum_le {ι : Type} (T : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ T, 0 ≤ f i) :
    ⌈∑ i ∈ T, f i⌉₊ ≤ ∑ i ∈ T, ⌈f i⌉₊ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T na ih =>
    rw [sum_insert na,sum_insert na]
    have h0 : 0 ≤ f a := h a (mem_insert_self a T)
    have h1 : 0 ≤ ∑ i ∈ T, f i := sum_nonneg fun i hi => h i (mem_insert_of_mem hi)
    exact (Nat.ceil_add_le _ _).trans
      (Nat.add_le_add_left (ih fun i hi => h i (mem_insert_of_mem hi)) _)

/-- A natural left shift divided by `2^N` is division by `2^e`. -/
theorem shiftEq (x e N : ℕ) (h : e ≤ N) :
    ((x <<< (N - e) : ℕ) : ℚ) / 2^N = (x:ℚ) / 2^e := by
  rw [Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show N = (N - e) + e by omega,pow_add]
  have : (0:ℚ) < 2^(N-e) := by positivity
  have : (0:ℚ) < 2^e := by positivity
  rw [show N - e + e - e = N - e by omega]
  field_simp

/-- The script's `powers t fresh returned v`: `unit = t - fresh`,
`d = min v (max unit (v - returned))`, `rest = unit - d`. -/
def powers (t fresh returned v : ℕ) : ℕ × ℕ :=
  let unit := t - fresh
  let d := min v (max unit (v - returned))
  (d, unit - d)

theorem powersBound {t a r v : ℕ} (hv : v ≤ t + r) :
    (powers t a r v).1 ≤ t ∧ 2 * (powers t a r v).1 + (powers t a r v).2 ≤ 2 * t := by
  simp only [powers]
  omega

/-- The shift in `roll` is a natural number: `9t + 2d + rest ≤ 11H`. -/
theorem rollExponent {H t a r v : ℕ} (hv : v ≤ t + r) (ht : t ≤ H) :
    9 * t + 2 * (powers t a r v).1 + (powers t a r v).2 ≤ 11 * H := by
  have := powersBound (a := a) hv
  omega

/-- Clearing a common denominator: `num * (scale/den) / scale = num / den` when `den ∣ scale`. -/
theorem scaleClear {num den scale : ℕ} (hd : 0 < den) (hs : 0 < scale) (dv : den ∣ scale) :
    ((num * (scale / den) : ℕ) : ℚ) / scale = (num:ℚ) / den := by
  obtain ⟨m,rfl⟩ := dv
  have hm : 0 < m := Nat.pos_of_mul_pos_left hs
  rw [Nat.mul_div_cancel_left m hd]
  push_cast
  field_simp

end Uniform2754.ChainThree.Quotient

#print axioms Uniform2754.ChainThree.Quotient.le_ceilDiv_mul
#print axioms Uniform2754.ChainThree.Quotient.ceilDiv_mul_lt
#print axioms Uniform2754.ChainThree.Quotient.ceilDiv_le_of_mul
#print axioms Uniform2754.ChainThree.Quotient.ceilDiv_mono
#print axioms Uniform2754.ChainThree.Quotient.ceilDiv_add_le
#print axioms Uniform2754.ChainThree.Quotient.accepted
#print axioms Uniform2754.ChainThree.Quotient.div_le_ceilDiv
#print axioms Uniform2754.ChainThree.Quotient.meshUp
#print axioms Uniform2754.ChainThree.Quotient.ceil_sum_le
#print axioms Uniform2754.ChainThree.Quotient.shiftEq
#print axioms Uniform2754.ChainThree.Quotient.powersBound
#print axioms Uniform2754.ChainThree.Quotient.rollExponent
#print axioms Uniform2754.ChainThree.Quotient.scaleClear
