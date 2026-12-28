import WarmFee2752

namespace WarmRound2752
open WarmFee2752
set_option Elab.async false

def up (d x : Nat) := (x + 2^d - 1) >>> d

theorem up_le (d x k : Nat) : up d x ≤ k ↔ x ≤ k * 2^d := by
  have pos : 0 < (2:Nat)^d := Nat.pow_pos (by decide)
  rw [up, Nat.shiftRight_eq_div_pow, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos,
    Nat.succ_mul]
  omega

theorem cover (d x : Nat) : x ≤ up d x * 2^d :=
  (up_le d x _).mp (Nat.le_refl _)

theorem fits {d x : Nat} (h : x ≤ 2^(170+d)) : up d x ≤ 2^170 :=
  (up_le d x _).mpr (by rw [← Nat.pow_add]; exact h)

theorem zero (d : Nat) : up d 0 = 0 :=
  Nat.eq_zero_of_le_zero ((up_le d 0 0).mpr (Nat.zero_le _))

theorem total_le {f g : Nat → Nat} {k : Nat} (n : Nat)
    (h : ∀ i < n, f i ≤ g i * k) : total f n ≤ total g n * k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,Nat.add_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

def rounded (d : Nat) (A : Rate) : Rate := fun x c n i => up d (A x c n i)

theorem fee_le (w : Weights) (A B : Rate) (x : WarmSource2752.Input) (c : Cell)
    (y d e : Nat) :
    fee w A B x c y ≤ fee w (rounded d A) (rounded e B) x c y * 2^(d+e) := by
  unfold fee
  rw [Nat.mul_right_comm _ (2048^_) (2^_), Nat.mul_right_comm _ (w.factorial _) (2^_)]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply total_le
  intro r _
  apply total_le
  intro a _
  apply total_le
  intro h _
  simp only [one,rounded]
  split
  · rw [Nat.pow_add]
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (cover d _))
      (Nat.mul_le_mul_right _ (cover e _))) (Nat.le_of_eq ?_)
    ac_rfl
  · exact Nat.zero_le _

theorem dot_le (n d e : Nat) (A B G : Nat → Nat)
    (h : ∀ i < n, A i ≤ B i * 2^d) :
    total (fun i => A i * G i) n ≤ total (fun i => B i * up e (G i)) n * 2^(d+e) := by
  apply total_le
  intro i hi
  rw [Nat.pow_add]
  refine Nat.le_trans (Nat.mul_le_mul (h i hi) (cover e _)) (Nat.le_of_eq ?_)
  ac_rfl

end WarmRound2752
