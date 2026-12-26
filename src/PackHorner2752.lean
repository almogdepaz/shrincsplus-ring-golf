import PackLimb2752

/-! The signer high-block Horner loop for a variable number of limbs.
The copied bytes are related to the full 26-limb value at the end. -/

namespace Alias29.U2752.Signer.PackHorner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 4096

variable {s t : MachineState} {a n : Nat}

structure Written (s t : MachineState) (a n : Nat) : Prop where
  regs : RegsPreserved clobbered s t
  frame : ∀ z : Word, z.toNat < a ∨ a+8*n ≤ z.toNat → t.getMem z = s.getMem z
  value : limbs t a n + 2^(64*n) * (t.getReg .x14).toNat =
    limbs s a n * (s.getReg .x7).toNat + (s.getReg .x14).toNat

private theorem merge (x y r c d z lo hi n : Nat)
    (first : y + 2^64*d = x*r+c) (rest : hi + 2^(64*n)*z = lo*r+d) :
    y + 2^64*hi + 2^(64*(n+1))*z = (x + 2^64*lo)*r + c := by
  rw [Nat.mul_succ, pow_add]
  calc
    _ = y + 2^64 * (hi + 2^(64*n)*z) := by ring
    _ = y + 2^64*d + 2^64*lo*r := by rw [rest]; ring
    _ = _ := by rw [first]; ring

theorem loop (pc : s.pc = if n = 0 then 27076 else 27040)
    (ptr : s.getReg .x16 = w a) (stop : s.getReg .x8 = w (a+8*n))
    (al : a%8 = 0) (ok : a+8*n ≤ 2^24) :
    ∃ t, Steps image s (9*n) (15*n) t ∧ t.pc = 27076 ∧ t.getReg .x16 = w (a+8*n) ∧
      Written s t a n := by
  induction n generalizing s a with
  | zero =>
    refine ⟨s, .refl _, pc, ptr, .refl _ _, fun _ _ => rfl, ?_⟩
    simp [limbs]
  | succ n ih =>
    obtain ⟨u, step, next, inc, regs, eq, keep⟩ :=
      limb (s := s) (by simpa using pc) ptr al (by omega)
    have iff0 : w (a+8) = s.getReg .x8 ↔ n = 0 := by
      rw [stop, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [if_congr iff0 rfl rfl] at next
    have end' : u.getReg .x8 = w (a+8+8*n) := by
      rw [regs _ (by decide), stop, show a+8+8*n = a+8*(n+1) by omega]
    obtain ⟨t, run, done, dest, rest⟩ := ih next inc end' (by omega) (by omega)
    rw [show a+8+8*n = a+8*(n+1) by omega] at dest
    have addr : (w a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    have other (z : Word) (ne : z.toNat ≠ a) := keep z (by intro h; rw [h, addr] at ne; contradiction)
    refine ⟨t, (step.trans run).of_eq (by omega) (by omega), done, dest,
      regs.trans rest.regs (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro z away
      exact (rest.frame z (by omega)).trans (other z (by omega))
    · have tail := rest.value
      rw [limbs_congr (s := s) (t := u) (a := a+8) (n := n) (by omega)
        (fun z lo _ => other z (by omega)), regs .x7 (by decide)] at tail
      rw [limbs_succ, limbs_succ s, rest.frame (w a) (by omega)]
      exact merge _ _ _ _ _ _ _ _ _ eq tail

def high (s : MachineState) := limbs s 0x72000 26

/-- Updates to the low strip alone preserve the high accumulator. -/
theorem high_congr (h : ∀ z : Word, 0x72000 ≤ z.toNat → z.toNat < 0x720d0 →
    t.getMem z = s.getMem z) : high t = high s :=
  limbs_congr (by decide) h

theorem high_zero (h : ∀ i < 26, s.getMem (w (0x72000 + 8*i)) = 0) : high s = 0 := by
  unfold high limbs
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]
  simp

theorem buffer (s : MachineState) : (readBuffer s 0x72000 208).toNat = high s :=
  limbs_buffer (a := 0x72000) (n := 26) s (by decide) (by decide)

theorem high_lt (s : MachineState) : high s < 2^(64*26) := by
  rw [← buffer]
  exact (readBuffer s 0x72000 208).isLt

/-- The tail only copies 203 bytes of the 208-byte accumulator. -/
theorem copied (s : MachineState) :
    readBuffer s 0x72000 203 = BitVec.ofNat (8*203) (high s) := by
  have eq : readBuffer s 0x72000 203 = (readBuffer s 0x72000 208).setWidth (8*203) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      readBuffer_getLsbD s _ _ _ hi, readBuffer_getLsbD s _ _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [eq, BitVec.toNat_setWidth, buffer, BitVec.toNat_ofNat]

end Alias29.U2752.Signer.PackHorner
