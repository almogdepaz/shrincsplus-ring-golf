import SignPackSplit

/-! Meaning of the signer's split and low-strip stores for a 192-bit
input, including both aligned and unaligned insertions. -/

namespace Alias29.U2752.Signer.PackDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {s : MachineState} {w k i j p : Nat}

theorem field_nat (s : MachineState) : (field s).toNat =
    (third s).toNat * 2^128 + ((second s).toNat * 2^64 + (first s).toNat) := by
  have a : (first s).toNat < 2^64 := (first s).isLt
  have b : (second s ++ first s).toNat < 2^128 := (second s ++ first s).isLt
  rw [field, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt a, Nat.shiftLeft_eq, Nat.shiftLeft_eq]

private theorem shifted_zero (x : Word) (k : Nat) : x >>> k = 0 ↔ x.toNat < 2^k := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0 : Word).toNat = 0 from rfl]
  constructor
  · intro h
    by_contra! ne
    exact absurd h (Nat.ne_of_gt (Nat.div_pos ne (by positivity)))
  · exact Nat.div_eq_of_lt

theorem checked_iff (s : MachineState) (lim : w < 128) :
    Checked s w ↔ (field s).toNat < 2^(64+w) := by
  have lo := (first s).isLt
  have hi := (second s).isLt
  rw [Checked, field_nat]
  split
  · rename_i hw
    rw [shifted_zero, BitVec.toNat_eq, show (0 : Word).toNat = 0 from rfl, pow_add]
    have h : 2^w < (2^64 : Nat) := Nat.pow_lt_pow_right (by decide) hw
    omega
  · rw [shifted_zero, show 64+w = 128+(w%64) by omega, pow_add]
    omega

theorem combine_bit (x y : Word) (hk : k ≤ 64) (hi : i < 64) :
    (combine x y k).getLsbD i = (y ++ x).getLsbD (k+i) := by
  rw [combine, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases h : k+i < 64
  · simp [h, show i < 64-k by omega]
  · simp [hi, h, show ¬i < 64-k by omega, show i-(64-k) = k+i-64 by omega,
      BitVec.getLsbD_of_ge x _ (by omega : 64 ≤ k+i)]

theorem high_eq (s : MachineState) (lim : w < 128) :
    high s w = (field s).extractLsb' w 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', field, high]
  split
  · rename_i h
    rw [combine_bit _ _ (by omega) hi, BitVec.getLsbD_append (x := third s)]
    simp [hi, show w+i < 64+64 by omega]
  · rw [combine_bit _ _ (by omega) hi, BitVec.getLsbD_append (x := third s),
      BitVec.getLsbD_append (x := third s), BitVec.getLsbD_append (x := second s)]
    simp only [hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)

theorem trim_bit (x : Word) (hk : k ≤ 64) (i : Nat) :
    (trim x k).getLsbD i = if i < k then x.getLsbD i else false := by
  rw [trim, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < k
  · simp [h, show 64-k+i < 64 by omega, show ¬64-k+i < 64-k by omega]
  · simp [h, show ¬64-k+i < 64 by omega]

theorem low_bit (s : MachineState) (lim : w < 128) (i : Nat) :
    (mid s w ++ low s w).getLsbD i = if i < w then (field s).getLsbD i else false := by
  rw [BitVec.getLsbD_append, mid, low, field, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases hw : w < 64
  · rw [if_pos hw, if_pos hw, trim_bit _ (by omega)]
    simp only [show (0 : Word) = 0#64 from rfl, BitVec.getLsbD_zero]
    split_ifs <;> first | rfl | omega
  · rw [if_neg hw, if_neg hw, trim_bit _ (by omega)]
    split_ifs <;> first | rfl | omega

theorem patch_bit (x y : Word) (hp : p ≤ 21032) (hj : j < 354) (hi : i < 64) :
    (Insert.patch p x y (word (8*j))).getLsbD i =
      if p ≤ 64*j+i then (y ++ x).getLsbD (64*j+i-p) else false := by
  have base := Insert.dst_nat hp
  have eq0 : word (8*j) = Insert.dst p ↔ j = p/64 := by
    rw [BitVec.toNat_eq, nat_word (by omega), base]
    omega
  have eq8 : word (8*j) = Insert.dst p+8 ↔ j = p/64+1 := by
    rw [BitVec.toNat_eq, nat_word (by omega), BitVec.toNat_add, base,
      show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have eq16 : word (8*j) = Insert.dst p+16 ↔ j = p/64+2 := by
    rw [BitVec.toNat_eq, nat_word (by omega), BitVec.toNat_add, base,
      show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Insert.patch, eq0, eq8, eq16]
  split
  · rename_i eq
    rw [if_pos (by omega : p ≤ 64*j+i), show 64*j+i-p = 64-p%64+i by omega,
      BitVec.or_comm, ← combine_bit x y (by omega : 64-p%64 ≤ 64) hi,
      combine, show 64-(64-p%64) = p%64 by omega]
  split
  · rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
    by_cases h : p ≤ 64*j+i
    · simp [h, hi, show 64*j+i-p < 64 by omega, show ¬ i < p%64 by omega,
        show i-p%64 = 64*j+i-p by omega]
    · simp [h, show i < p%64 by omega]
  split
  · rw [if_pos (by omega : p ≤ 64*j+i), BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      if_neg (by omega : ¬64*j+i-p < 64), show 64*j+i-p-64 = 64-p%64+i by omega]
  · rw [show (0 : Word) = 0#64 from rfl, BitVec.getLsbD_zero]
    split
    · exact (BitVec.getLsbD_of_ge (y ++ x) (64*j+i-p) (by omega)).symm
    · rfl

end Alias29.U2752.Signer.PackDigit
