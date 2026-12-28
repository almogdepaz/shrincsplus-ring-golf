import WarmSweep2752

namespace WarmPlanes2752
open WarmDemand2752 WarmSweep2752 WarmPath2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

def pack (p : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | d+1 => a (d+1) + 2^p * pack p a d

theorem drop (p : Nat) (a : Nat → Nat) (k d : Nat) (hd : d ≤ k)
    (fit : ∀ n ≤ k, a n < 2^p) :
    pack p a k >>> (p*(k-d)) = pack p a d := by
  rw [Nat.shiftRight_eq_div_pow]
  induction k with
  | zero =>
    have e : d = 0 := by omega
    simp [e]
  | succ k ih =>
    by_cases h : d = k+1
    · simp [h]
    have le : d ≤ k := by omega
    have e : p*(k+1-d) = p + p*(k-d) := by
      rw [show k+1-d = k-d+1 by omega, Nat.mul_succ, Nat.add_comm]
    have hp : 0 < (2:Nat)^p := Nat.pow_pos (by decide)
    rw [e, Nat.pow_add, ← Nat.div_div_eq_div_mul, pack,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (fit _ (Nat.le_refl _)), Nat.zero_add]
    exact ih le (fun n hn => fit n (by omega))

theorem read_plane (p : Nat) (a : Nat → Nat) (k d : Nat) (hd : d ≤ k)
    (fit : ∀ n ≤ k, a n < 2^p) :
    (pack p a k >>> (p*(k-d))) % 2^p = a d := by
  rw [drop p a k d hd fit]
  cases d with
  | zero => exact Nat.mod_eq_of_lt (fit _ hd)
  | succ d => rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fit _ hd)]

theorem unit_pack (p : Nat) (a : Nat → Nat) (d : Nat)
    (h : ∀ n ≤ d, a n = if n = 0 then 1 else 0) :
    pack p a d = 1 <<< (p*d) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  induction d with
  | zero => simp [pack, h 0 (Nat.le_refl _)]
  | succ d ih =>
    rw [pack, h _ (Nat.le_refl _), if_neg (by omega : d+1 ≠ 0), Nat.zero_add,
      ih (fun n hn => h _ (by omega)), Nat.mul_succ, Nat.add_comm (p*d), Nat.pow_add]

theorem zero_pack (p : Nat) (a : Nat → Nat) (d : Nat) (h : ∀ n ≤ d, a n = 0) :
    pack p a d = 0 := by
  induction d with
  | zero => exact h 0 (Nat.le_refl _)
  | succ d ih =>
    rw [pack, h _ (Nat.le_refl _), ih (fun n hn => h _ (by omega)), Nat.mul_zero,
      Nat.zero_add]

structure Planes (fs : List Level) (D p : Nat) where
  sheet : Nat → Nat → Nat
  fit : ∀ r n, r ≤ 512 → n ≤ D → sheet r n < 2^p
  unit : ∀ r n, r ≤ 512 → n ≤ D → terminal fs r = true →
    sheet r n = if n = 0 then 1 else 0
  path : ∀ r n, r ≤ 512 → n ≤ D → 0 < sheet r n → Path fs r n

def view {fs : List Level} {D p : Nat} (a : Planes fs D p) : View fs D p where
  word r d := pack p (a.sheet r) d
  stopped r d hr hd ht := unit_pack _ _ _ (fun n hn => a.unit r n hr (Nat.le_trans hn hd) ht)
  zero r d hr hd dead := zero_pack _ _ _ fun n hn =>
    vanishes hr hn dead (a.path r n hr (Nat.le_trans hn hd))
  project r d k hr hd hk := drop _ _ _ _ hd (fun n hn => a.fit r n hr (Nat.le_trans hn hk))

end WarmPlanes2752
