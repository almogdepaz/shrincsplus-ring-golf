import HT3ResumeState2752

/-! Recover the draw inputs at frames 3 and 4 from installed START
addresses, completed lengths and the two saved cursor words. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

variable {l : Level} {s init before : MachineState}

def starts := [0x92180,0x921c0,0x92200,0x92240]

def retained (before s : MachineState) :=
  ∀ q ∈ starts, read s q = read before q

def Level.childCap : Level → Nat | .three => 1492 | .four => 543

/-- Lengths before filtering. The USED inputs to the following
combination are separate lengths read after filtering. -/
structure Lists (l : Level) (s : MachineState) : Prop where
  left : ∃ i ≤ l.childCap, read s (l.kid+44) = read s l.kid + 32*i
  right : ∃ j ≤ l.childCap, read s (l.kid+108) = read s (l.kid+64) + 32*j
  bound : step l s ≤ 2984
  cursor : cur l s = 0 ∨ (step l s < 2984 ∧ Address (cur l s))

theorem installed (heap : Frames.Heap 823 init before) (same : retained before s) (l : Level) :
    Edge (read s l.kid) ∧ Edge (read s (l.kid+64)) ∧
    read s l.kid ≤ 2^22 ∧ read s (l.kid+64) ≤ 2^22 := by
  rw [same _ (by cases l <;> decide),same _ (by cases l <;> decide)]
  cases l
  · have x : read before 0x92180 = 0x1f0fb0 :=
      congrArg BitVec.toNat (heap.readback 6 (by decide) (by decide)).start
    have y : read before 0x921c0 = 0x20b350 :=
      congrArg BitVec.toNat (heap.readback 7 (by decide) (by decide)).start
    simp only [Level.kid,show 0x92180+64 = (0x921c0 : Nat) by decide,x,y]
    unfold Edge; decide
  · have x : read before 0x92200 = 0x2256f0 :=
      congrArg BitVec.toNat (heap.readback 8 (by decide) (by decide)).start
    have y : read before 0x92240 = 0x22efa8 :=
      congrArg BitVec.toNat (heap.readback 9 (by decide) (by decide)).start
    simp only [Level.kid,show 0x92200+64 = (0x92240 : Nat) by decide,x,y]
    unfold Edge; decide

theorem Lists.ready (v : Lists l s) (heap : Frames.Heap 823 init before)
    (same : retained before s) : Ready l s := by
  obtain ⟨a,b,ha,hb⟩ := installed heap same l
  obtain ⟨i,hi,left⟩ := v.left
  obtain ⟨j,hj,right⟩ := v.right
  have upper : l.childCap ≤ 1492 := by cases l <;> decide
  have sub (p k : Nat) : w (p+32*k) - w p = w (32*k) := by
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_comm]
    exact (bv_ofNat_add _ _).symm
  refine ⟨⟨a,b,?_,?_,?_⟩,v.bound,v.cursor⟩
  · unfold Edge at a ⊢; omega
  · unfold Edge at b ⊢; omega
  rw [total,left,right,sub,sub,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    small (by omega),small (by omega),Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
  omega

#print axioms installed
#print axioms Lists.ready
end Alias29.U2752.HT3.Resume
