import HT3FrameFiveLayout2752

/-! Run the frame-5 batch into the next seek. Recover the exact
COMPLETE and USED words, and read the filtered pointers alongside
the four untouched lists needed by frames 4 and 3. -/
namespace Alias29.U2752.HT3.FrameFive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w survivors read_congr)
open TopCombine (loc)
open Before (Slots)
open Grandchild (Installed)
open PendingRead (cur)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {ys : Items} {c : ExecCost} {z : Sizes}

/-- Exclude END, COMPLETE, USED and the frame-5 records and output. -/
abbrev Outside (q : Nat) :=
  0x92000 ≤ q ∧ q%4 = 0 ∧ q+4 ≤ 2^24 ∧ q ≠ 0x92144 ∧ q ≠ 0x9216c ∧
    q ≠ 0x92174 ∧ (q < 0x1d6c10 ∨ 0x1ef860 ≤ q)

def Mem (s t : MachineState) := ∀ q, Outside q → read t q = read s q

theorem Mem.link (h : Mem s t) : t.getMem 0xb2000 = s.getMem 0xb2000 := by
  have lo : (extractWord32 (t.getMem 0xb2000) 0).toNat =
      (extractWord32 (s.getMem 0xb2000) 0).toNat := h 0xb2000 (by decide)
  have hi : (extractWord32 (t.getMem 0xb2000) 1).toNat =
      (extractWord32 (s.getMem 0xb2000) 1).toNat := h 0xb2004 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  omega

theorem Mem.slots {p n : Nat} (h : Mem s t) (a : Slots s p n)
    (range : 0x1ef860 ≤ p ∧ p%4=0 ∧ p+4*n ≤ 2^24) : Slots t p n := by
  intro i lt
  rw [h _ (by unfold Outside; omega)]
  exact a i lt

theorem Mem.installed (h : Mem s t) (p : Installed s ra)
    (regs : ∀ r ∈ Before.stable, t.getReg r = s.getReg r) : Installed t ra := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  have old : ∀ q ∈ 0x920f4 :: Before.fixed, Outside q := by decide
  have more : ∀ q ∈ Grandchild.extra, Outside q := by decide
  exact ⟨p.initial.move ⟨regs,h.link,fun q hq => h q (old q hq)⟩,
    init,before,heap,fun q hq => (h q (more q hq)).trans (same q hq)⟩

/-- The count at entry to frame 5 and its filtered length are
different quantities. COMPLETE uses the former and USED uses the latter. -/
structure Saved (s t : MachineState) (z : Sizes) (n : Nat) : Prop where
  mem : Mem s t
  regs : ∀ r ∈ Before.stable, t.getReg r = s.getReg r
  frame : t.getReg .x4 = 0x92100
  mode : t.getReg .x7 = 1
  complete : read t 0x9216c = 0x1d6c10+32*z.old5
  used : read t 0x92174 = 0x1ee110+4*n
  slots : Slots t 0x1ee110 n
  count : n ≤ 1492

variable {n : Nat}

theorem Saved.move (a : Saved s t z n) (e : TopSeek.Kept t u)
    (frame : u.getReg .x4 = t.getReg .x4) : Saved s u z n := by
  have regs : ∀ r ∈ Before.stable, r ∉ TopSeek.scratch := by decide
  refine ⟨fun q ok => (read_congr e.mem q).trans (a.mem q ok),
    fun r hr => (e.regs r (regs r hr)).trans (a.regs r hr),frame.trans a.frame,
    (e.regs _ (by decide)).trans a.mode,(read_congr e.mem _).trans a.complete,
    (read_congr e.mem _).trans a.used,?_,a.count⟩
  intro i lt
  rw [read_congr e.mem]
  exact a.slots i lt

theorem Saved.input (a : Saved s t z n) (v : Input s z) :
    Grandchild.Input t (z.next n a.count) := by
  have h := a.mem
  refine ⟨⟨(h _ (by decide)).trans v.count2,(h _ (by decide)).trans v.count3,
    a.complete,a.used,(h _ (by decide)).trans v.used6,(h _ (by decide)).trans v.used7,
    a.slots,?_,?_,?_,?_⟩,a.frame,by rw [a.mode]; decide,(h _ (by decide)).trans v.count4,
    (h _ (by decide)).trans v.used8,(h _ (by decide)).trans v.used9,?_,?_⟩
  · exact h.slots (n := z.n6) v.rows6 (by have := z.rows6; omega)
  · exact h.slots (n := z.n7) v.rows7 (by have := z.rows7; omega)
  · rw [PendingRead.step,h _ (by decide)]; exact v.bound
  · rw [PendingRead.step,cur,h _ (by decide),h _ (by decide)]; exact v.cursor
  · exact h.slots (n := z.n8) v.rows8 (by have := z.rows8; omega)
  · exact h.slots (n := z.n9) v.rows9 (by have := z.rows9; omega)

theorem Saved.closed (a : Saved s t z n)
    (closed : Grandchild.Closed s (z.next 0 (by decide))) :
    Grandchild.Closed t (z.next n a.count) := by
  unfold Grandchild.Closed Grandchild.total
  rw [a.mem 0x920dc (by decide),a.mem 0x920d8 (by decide),a.mem 0x92180 (by decide),
    a.mem 0x921ac (by decide),a.mem 0x921c0 (by decide),a.mem 0x921ec (by decide)]
  exact closed

theorem transfer (p : Installed s ra) (out : Batch im b z s t ys c) :
    t.pc = loc b 141 ∧ Saved s t z (survivors ys).length := by
  have mem : Mem s t := by
    rintro q ⟨lo,al,hi,e,f,g,apart⟩
    exact out.unchanged q ⟨al,hi⟩ (.inr (by omega)) e f g apart
  have kept : ∀ r ∈ Before.stable, r ∉ TopCombine.scratch ++ Loop.changed := by decide
  have regs : ∀ r ∈ Before.stable, t.getReg r = s.getReg r := fun r hr => out.regs r (kept r hr)
  have different : w (z.layout.f-64) ≠ t.getReg .x6 := by
    rw [regs _ (by decide),p.initial.control.root]
    change 0x92100#64 ≠ 0x92040#64
    decide
  have pc := out.pc
  have mode := out.mode
  rw [if_neg different] at pc mode
  refine ⟨?_,mem,regs,out.cursor,mode,out.completeEq,out.used,
    Grandchild.slots (g := z.layout) out (by change 0x2060 ≤ 0x1d6c10; decide)
      z.bounds.aligned.2,(TopBatch.survivors_length ys).trans out.size⟩
  rw [pc,TopBatch.seek,loc,loc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

#print axioms Mem.installed
#print axioms Saved.input
#print axioms Saved.closed
#print axioms transfer
end Alias29.U2752.HT3.FrameFive
