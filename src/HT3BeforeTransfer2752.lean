import HT3BeforeLists2752

/-! Keep the pending frame-2 data through the frame-3 batch. The
filtered positions, count and endpoint of frame 3 are outputs. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

variable {s t u v : MachineState} {im : Image} {b ra : Word}

variable {z : Counts} {ys : Items} {c : ExecCost} {n : Nat}

structure AtTwo (s : MachineState) (ra : Word) (z : Counts) (n : Nat) : Prop where
  control : Control s ra
  headers : Headers s
  pending : Pending s z
  frame : s.getReg .x4 = 0x92080
  mode : s.getReg .x7 = 1
  used : read s 0x920f4 = 0x1ae7f8+4*n
  right : Last.ListData s 0x1ae7f8 n
  size : n ≤ 7183

def Outside (s t : MachineState) :=
  ∀ q, 0x2060 ≤ q → q%4=0 → q+4 ≤ 2^24 → q ≠ 0x920c4 → q ≠ 0x920ec → q ≠ 0x920f4 →
    (q < 0x13e438 ∨ 0x1b5834 ≤ q) → read t q = read s q

theorem Outside.headers (h : Outside s t) (v : Headers s) : Headers t := by
  have ok : ∀ q ∈ fixed, 0x2060 ≤ q ∧ q%4=0 ∧ q+4 ≤ 2^24 ∧
      q ≠ 0x920c4 ∧ q ≠ 0x920ec ∧ q ≠ 0x920f4 ∧ q < 0x13e438 := by decide
  apply v.move
  intro q mem
  obtain ⟨lo,al,hi,e,f,g,lt⟩ := ok q mem
  exact h q lo al hi e f g (.inl lt)

theorem Outside.pending (h : Outside s t) (v : Pending s z) : Pending t z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans v.count
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans v.used4
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans v.used5
  · intro i lt
    have := z.four
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.rows4 i lt
  · intro i lt
    have := z.five
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.rows5 i lt

private theorem combine (x y : Word)
    (lo : (extractWord32 x 0).toNat = (extractWord32 y 0).toNat)
    (hi : (extractWord32 x 1).toNat = (extractWord32 y 1).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  omega

theorem Outside.link (h : Outside s t) : t.getMem 0xb2000 = s.getMem 0xb2000 :=
  combine _ _
    (h 0xb2000 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0xb2004 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem transfer (h : Initial s ra) (v : Incoming s z)
    (out : Loop.Batch im b z.three 0x92040 524288 s t ys c) :
    t.pc = loc b 141 ∧ AtTwo t ra z (survivors ys).length ∧ Outside s t := by
  have mem : Outside s t := fun q lo al hi e f g apart =>
    out.unchanged q ⟨al,hi⟩ (.inr lo) e f g apart
  have kept : ∀ r ∈ stable, r ∉ TopCombine.scratch ++ Loop.changed := by decide
  have control := h.control.move (fun r hr => out.regs r (kept r hr)) mem.link
  have different : w (z.three.f-64) ≠ t.getReg .x6 := by
    rw [control.root]
    change 0x92080#64 ≠ 0x92040#64
    decide
  have pc := out.pc
  have mode := out.mode
  rw [if_neg different] at pc mode
  refine ⟨?_,⟨control,mem.headers h.staticWords,mem.pending v.toPending,
    out.cursor,mode,out.used,(Last.child out z.rightSpace.aligned.2).1,
    (TopBatch.survivors_length ys).trans out.size⟩,mem⟩
  rw [pc,TopBatch.seek,loc,loc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

#print axioms Outside.pending
#print axioms transfer
end Alias29.U2752.HT3.Before
