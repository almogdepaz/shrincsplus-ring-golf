import LeafMadd2752

/-! Calls through x31 in both HT3 leaf loops. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

def callPC (sign poly : Bool) := if poly then chain sign + 52 else coefficient sign + 24
def callRegs : List Reg := .x31 :: maddRegs
variable {sign poly : Bool} {s : MachineState}

private theorem enter (pc : s.pc = callPC sign poly) :
    Steps (image sign) s 1 1 ((s.setReg .x31 (callPC sign poly + 4)).setPC (maddPC sign)) := by
  have instruction : ∃ off, fetch (image sign) s = some (.base (.JAL .x31 off)) ∧
      callPC sign poly + signExtend21 off = maddPC sign := by
    cases poly
    · have f := CodeAt.fetch_at (coef_at sign) 6
        (if sign then 0x29000fef else 0x25c00fef) rfl s pc
      cases sign
      · exact ⟨604, f.trans rfl, rfl⟩
      · exact ⟨656, f.trans rfl, rfl⟩
    · have f := CodeAt.fetch_at (chain_at sign) 13
        (if sign then 0x20c00fef else 0x1f800fef) rfl s pc
      cases sign
      · exact ⟨504, f.trans rfl, rfl⟩
      · exact ⟨524, f.trans rfl, rfl⟩
  obtain ⟨off, f, dest⟩ := instruction
  refine .step f ?_ (.refl _)
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, dest]
  rfl

theorem call_run (pc : s.pc = callPC sign poly) :
    ∃ t, Steps (image sign) s 41 62 t ∧ t.pc = callPC sign poly + 4 ∧
      RegsPreserved callRegs s t ∧ t.mem = s.mem ∧
      (t.getReg .x25, acc t) = madd (acc s) (s.getReg .x19) (addend s) (s.getReg .x26) := by
  let u := (s.setReg .x31 (callPC sign poly + 4)).setPC (maddPC sign)
  obtain ⟨t, r, ret, keep, mem, data⟩ := madd_run (s := u) (sign := sign) rfl
  refine ⟨t, (enter pc).trans r, ret.trans ?_, ?_, mem, data⟩
  · change (callPC sign poly + 4) &&& ~~~1#64 = _
    cases sign <;> cases poly <;> decide
  · intro x hx
    rw [keep x (fun h => hx (List.mem_cons_of_mem _ h))]
    have ne : Reg.x31 ≠ x := by rintro rfl; exact hx (by decide)
    exact MachineState.getReg_setReg_ne _ _ _ _ ne

/-- Byte offset of a coefficient and its three words. -/
def coeff (i : Nat) : Word := BitVec.ofNat 64 (0x5000 + 24*i)
def words (s : MachineState) (i : Nat) : Triple :=
  (s.getMem (coeff i), s.getMem (coeff i + 8), s.getMem (coeff i + 16))

theorem coeff_nat {i : Nat} (hi : i ≤ 25) : (coeff i).toNat = 0x5000 + 24*i := by
  rw [coeff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem valid_coeff {i : Nat} (hi : i < 25) {d : Word} (hd : d = 0 ∨ d = 8 ∨ d = 16) :
    accessValid (coeff i + d) 8 = true := by
  have small : d.toNat = 0 ∨ d.toNat = 8 ∨ d.toNat = 16 := by
    rcases hd with rfl | rfl | rfl <;> decide
  have b : 0x5000 + 24*i + d.toNat < 2^64 := by omega
  apply accessValid_of_nat <;> rw [BitVec.toNat_add, coeff_nat (by omega), Nat.mod_eq_of_lt b]
  · unfold MEMORY_BYTES
    omega
  · omega

theorem coeff_succ (i : Nat) : coeff (i+1) = coeff i + 24 := by
  unfold coeff
  rw [Nat.mul_add, ← Nat.add_assoc, BitVec.ofNat_add]
  rfl

#print axioms call_run
end Alias29.U2752.LeafPoly
