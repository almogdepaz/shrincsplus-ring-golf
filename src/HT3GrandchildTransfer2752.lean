import HT3GrandchildLayout2752

/-! Frame 4 is the last grandchild processed. Recover the pending
seek inputs and the exact filtered slots from its actual output. -/
namespace Alias29.U2752.HT3.Grandchild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (Initial Slots Incoming)
open PendingRead (cur Address Ready)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {init before : MachineState} {n i j : Nat}

variable {z : Sizes} {ys : Items} {c : ExecCost}

/-- Read each slot from the output, retaining the lower bound
on its address through compaction. -/
private theorem low {g : Loop.Layout} {p : Nat} (cur : Loop.Current g s ys)
    (out : TopBatch.Output s p (survivors ys)) (lt : i < (survivors ys).length) :
    g.a ≤ read s (p+4*i) := by
  induction ys generalizing p i with
  | nil => simp [survivors] at lt
  | cons item ys ih =>
    obtain ⟨x,flag⟩ := item
    have rest : Loop.Current g s ys := fun a b m => cur a b (List.mem_cons_of_mem _ m)
    rw [survivors] at out lt
    by_cases zero : flag = 0
    · rw [if_pos zero] at out lt
      obtain ⟨head,tail⟩ := out
      cases i with
      | zero =>
        rw [Nat.mul_zero,Nat.add_zero,head]
        exact (cur x flag List.mem_cons_self).1
      | succ i =>
        rw [show p+4*(i+1) = p+4+4*i by omega]
        exact ih rest tail (by simpa using lt)
    · rw [if_neg zero] at out lt
      exact ih rest out lt

theorem slots {g : Loop.Layout} {p m : Nat} (out : Loop.Batch im b g p m s t ys c)
    (start : 0x2060 ≤ g.a) (al : g.a%8 = 0) : Slots t g.d (survivors ys).length := by
  intro i lt
  obtain ⟨align,hi⟩ := (Last.child out al).1.slots i lt
  have lo := start.trans (low out.current out.output lt)
  constructor <;> rw [small (by omega)]
  exacts [lo,hi,align]

def Mem (s t : MachineState) :=
  ∀ q, 0x2060 ≤ q → q%4=0 → q+4 ≤ 2^24 → q ≠ 0x92104 → q ≠ 0x9212c → q ≠ 0x92134 →
    (q < 0x1bc870 ∨ 0x1d54c0 ≤ q) → read t q = read s q

theorem Mem.saved (h : Mem s t) (q : Nat)
    (mem : q ∈ 0x920f4 :: Before.fixed) : read t q = read s q := by
  have ok : ∀ q ∈ 0x920f4 :: Before.fixed, 0x2060 ≤ q ∧ q%4=0 ∧ q+4 ≤ 2^24 ∧
      q ≠ 0x92104 ∧ q ≠ 0x9212c ∧ q ≠ 0x92134 ∧ q < 0x1bc870 := by decide
  obtain ⟨lo,al,hi,e,f,g,lt⟩ := ok q mem
  exact h q lo al hi e f g (.inl lt)

theorem Mem.field (h : Mem s t) (q : Nat)
    (ok : 0x92000 ≤ q ∧ q%4=0 ∧ q < 0x92200 ∧ q ≠ 0x92104 ∧ q ≠ 0x9212c ∧ q ≠ 0x92134) :
    read t q = read s q :=
  h q (by omega) ok.2.1 (by omega) ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2 (by omega)

theorem Mem.earlier (h : Mem s t) (a : Earlier s z) : Earlier t z := by
  refine ⟨(h.field _ (by decide)).trans a.count2,(h.field _ (by decide)).trans a.count3,
    (h.field _ (by decide)).trans a.complete5,(h.field _ (by decide)).trans a.used5,
    (h.field _ (by decide)).trans a.used6,(h.field _ (by decide)).trans a.used7,
    ?_,?_,?_,?_,?_⟩
  · intro i lt
    have := z.rows5
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact a.rows5 i lt
  · intro i lt
    have := z.rows6
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact a.rows6 i lt
  · intro i lt
    have := z.rows7
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact a.rows7 i lt
  · rw [PendingRead.step,h.field _ (by decide)]; exact a.bound
  · rw [PendingRead.step,cur,h.field _ (by decide),h.field _ (by decide)]; exact a.cursor

theorem Mem.closed (h : Mem s t) (a : Closed s z) : Closed t z := by
  unfold Closed total
  rw [h.field 0x920dc (by decide),h.field 0x920d8 (by decide),h.field 0x92180 (by decide),
    h.field 0x921ac (by decide),h.field 0x921c0 (by decide),h.field 0x921ec (by decide)]
  exact a

theorem Mem.link (h : Mem s t) : t.getMem 0xb2000 = s.getMem 0xb2000 := by
  have eq (q : Nat) (ok : q = 0xb2000 ∨ q = 0xb2004) : read t q = read s q :=
    h q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have lo : (extractWord32 (t.getMem 0xb2000) 0).toNat =
      (extractWord32 (s.getMem 0xb2000) 0).toNat := eq _ (.inl rfl)
  have hi : (extractWord32 (t.getMem 0xb2000) 1).toNat =
      (extractWord32 (s.getMem 0xb2000) 1).toNat := eq _ (.inr rfl)
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  omega

structure AtThree (s : MachineState) (ra : Word) (z : Sizes) (n : Nat) : Prop where
  initial : Initial s ra
  earlier : Earlier s z
  frame : s.getReg .x4 = 0x920c0
  mode : s.getReg .x7 = 1
  limit : read s 0x920c8 = 0x176618
  ready : Ready s
  count : n ≤ 1492
  used : read s 0x92134 = 0x1d3d70+4*n
  list : Slots s 0x1d3d70 n

theorem AtThree.input (a : AtThree s ra z n) : Incoming s (z.pack n a.count) :=
  ⟨⟨a.earlier.count2,a.used,a.earlier.used5,a.list,a.earlier.rows5⟩,a.frame,
    by rw [a.mode]; decide,a.earlier.count3,a.earlier.used6,a.earlier.used7,
    a.earlier.rows6,a.earlier.rows7⟩

theorem AtThree.move (v : AtThree s ra z n) (e : TopSeek.Kept s t)
    (frame : t.getReg .x4 = s.getReg .x4) : AtThree t ra z n := by
  have mem : Mem s t := fun q _ _ _ _ _ _ _ => read_congr e.mem q
  have regs : ∀ r ∈ Before.stable, r ∉ TopSeek.scratch := by decide
  refine ⟨v.initial.move ⟨fun r hr => e.regs r (regs r hr),mem.link,mem.saved⟩,
    mem.earlier v.earlier,frame.trans v.frame,(e.regs _ (by decide)).trans v.mode,
    (read_congr e.mem _).trans v.limit,v.ready.move e,v.count,(read_congr e.mem _).trans v.used,?_⟩
  intro i lt
  rw [read_congr e.mem]
  exact v.list i lt

theorem Mem.ready (mem : Mem s t) (heap : Frames.Heap 823 init before)
    (same : Same before s) (data : Earlier t z)
    (complete : read t 0x9212c = 0x1bc870+32*z.old4) : Ready t := by
  have static := header heap same
  have four := mem.field 0x92100 (by decide)
  have five := mem.field 0x92140 (by decide)
  exact PendingRead.ready_of_lengths (s := t) (i := z.old4) (j := z.old5) heap
    (four.trans (same 0x92100 (by decide))) (five.trans (same 0x92140 (by decide))) z.four z.five
    (by rw [four,static.start]; exact complete)
    (by rw [five,static.five]; exact data.complete5) data.bound data.cursor

set_option maxHeartbeats 520000

abbrev FinalBatch (im : Image) (b : Word) (z : Sizes) (s t : MachineState) (ys : Items)
    (c : ExecCost) := Loop.Batch im b z.layout 0x92080 256 s t ys c

private theorem preserve (out : FinalBatch im b z s t ys c) :
    Mem s t ∧ Before.Preserved s t := by
  have mem : Mem s t := fun q lo al hi e f g apart =>
    out.unchanged q ⟨al,hi⟩ (.inr lo) e f g apart
  have kept : ∀ r ∈ Before.stable, r ∉ TopCombine.scratch ++ Loop.changed := by decide
  exact ⟨mem,fun r hr => out.regs r (kept r hr),mem.link,mem.saved⟩

private theorem destination (p : Initial t ra) (out : FinalBatch im b z s t ys c) :
    t.pc = loc b 141 ∧ t.getReg .x4 = 0x920c0 ∧ t.getReg .x7 = 1 := by
  have different : w (z.layout.f-64) ≠ t.getReg .x6 := by
    rw [p.control.root]
    change 0x920c0#64 ≠ 0x92040#64
    decide
  have pc := out.pc
  have mode := out.mode
  rw [if_neg different] at pc mode
  refine ⟨?_,out.cursor,mode⟩
  rw [pc,TopBatch.seek,loc,loc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

private theorem list (out : FinalBatch im b z s t ys c) :
    Slots t 0x1d3d70 (survivors ys).length :=
  slots (g := z.layout) out (show 0x2060 ≤ 0x1bc870 by decide) z.bounds.aligned.2

theorem transfer (heap : Frames.Heap 823 init before) (same : Same before s)
    (p : Initial s ra) (a : Input s z)
    (out : Loop.Batch im b z.layout 0x92080 256 s t ys c) :
    t.pc = loc b 141 ∧ AtThree t ra z (survivors ys).length ∧ Mem s t := by
  obtain ⟨mem,pres⟩ := preserve (z := z) out
  have initial := p.move pres
  obtain ⟨pc,pos,mode⟩ := destination (z := z) initial out
  have data := mem.earlier a.toEarlier
  have complete := out.completeEq
  have used := out.used
  have F : z.layout.f = 0x92100 := rfl
  rw [F, show z.layout.a = 0x1bc870 from rfl,show z.layout.r = z.old4 from rfl] at complete
  rw [F, show z.layout.d = 0x1d3d70 from rfl] at used
  have ready := mem.ready heap same data complete
  have lim := (mem.field 0x920c8 (by decide)).trans (header heap same).limit3
  exact ⟨pc,⟨initial,data,pos,mode,lim,ready,
    (TopBatch.survivors_length ys).trans out.size,used,list (z := z) out⟩,mem⟩

#print axioms slots
#print axioms AtThree.input
#print axioms transfer
end Alias29.U2752.HT3.Grandchild
