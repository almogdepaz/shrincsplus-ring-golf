import HT3LoopRun2752

/-! Caller-side conditions on the unmodified state at full.
No later register values or memory reads are premises. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w read Valid small completed read_congr)
open TopBatch.Next (Ready Cursor turns preserve)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m : Nat}

structure Input (g : Layout) (p m : Nat) (s : MachineState) : Prop extends Bounds g p m where
  frame : s.getReg .x4 = w g.f
  nonroot : s.getReg .x4 ≠ s.getReg .x6
  mode : s.getReg .x7 ≠ 0
  ports : TopHash.Ports s
  capacity : 0 < g.cap
  start : read s g.f = g.a
  endEq : read s (g.f+4) = g.a+32*g.r
  kids : read s (g.f+16) = g.kids
  parentEq : read s (g.f+20) = p
  modulus : read s (p+12) = m
  out : read s (g.f+48) = g.d
  empty : read s (g.f+52) = g.d
  stop : read s (g.f+56) = g.d+4*g.cap
  leftStart : read s (g.kids+48) = g.l
  leftEnd : read s (g.kids+52) = g.row g.m
  rightStart : read s (g.kids+112) = g.q
  rightEnd : read s (g.kids+116) = g.col g.n
  left : ∀ i < g.m, TopHash.Span (w (read s (g.row i))) 32
  right : ∀ j < g.n, TopHash.Span (w (read s (g.col j))) 32

theorem complete (g : Layout) (s : MachineState) (z : Nat)
    (ok : Valid z) (ne : z ≠ g.f+44) : read (completed s g.f) z = read s z := by
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  exact TopBatch.read_other _ _ ⟨by omega,by omega⟩ ok (Ne.symm ne)

theorem Input.initial (h : Input g p m s) : TopBatch.Next.Initial g s := by
  obtain ⟨_,af,fk⟩ := g.frame
  obtain ⟨ak,ka⟩ := g.children
  have := g.slots.2
  have := g.array.2
  have eq := complete g s
  refine ⟨h.frame,h.nonroot,h.mode,h.capacity,h.kids,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.leftStart,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.leftEnd,
    ⟨(eq _ ⟨af,by omega⟩ (by omega)).trans h.start,?_,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.out,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.stop,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.rightStart,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.rightEnd,?_,?_⟩,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.empty⟩
  · exact (TopBatch.read_same s _ (s.getWord32 _).isLt).trans h.endEq
  · intro i lt
    obtain ⟨al,lo,hi⟩ := g.left
    have v := h.left i lt
    unfold TopBatch.Next.Layout.row at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]
    exact ⟨by have := v.align; omega,v.hi⟩
  · intro j lt
    obtain ⟨al,lo,hi⟩ := g.right
    have v := h.right j lt
    unfold TopBatch.Next.Layout.col at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]
    exact ⟨by have := v.align; omega,v.hi⟩

theorem Input.fields (h : Input g p m s) (regs : RegsPreserved TopCombine.scratch s t)
    (mem : t.mem = (completed s g.f).mem) : Fields g p m g.r t := by
  obtain ⟨_,af,fk⟩ := g.frame
  obtain ⟨lo,ap,sep⟩ := h.parent
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have eq (z : Nat) (v : Valid z) (ne : z ≠ g.f+44) :
      read t z = read s z := (read_congr mem z).trans (complete g s z v ne)
  refine ⟨⟨(regs _ (by decide)).trans h.ports.mode,(regs _ (by decide)).trans h.ports.src,
    (regs _ (by decide)).trans h.ports.bytes,(regs _ (by decide)).trans h.ports.dst,
    (regs _ (by decide)).trans h.ports.radix⟩,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.parentEq,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.modulus,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.endEq,?_,?_⟩
  · intro i lt
    obtain ⟨al,l,hi⟩ := g.left
    have v := h.left i lt
    unfold TopBatch.Next.Layout.row at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]
    exact ⟨v.lo,by have := v.hi; omega,v.align⟩
  · intro j lt
    obtain ⟨al,l,hi⟩ := g.right
    have v := h.right j lt
    unfold TopBatch.Next.Layout.col at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]
    exact ⟨v.lo,by have := v.hi; omega,v.align⟩

def setup (g : Layout) := if 0 < g.m then 11 else 10
def comparisons (g : Layout) := (g.n+1)*g.m

theorem begin_batch (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Travel im b g p m g.r (comparisons g) t [] := by
  obtain ⟨u,st,here,ready,reg,mem,cur⟩ := TopBatch.Next.load code.batch pc h.initial
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (0 < g.m) := by
    rw [TopCombine.leftMore,cur,ready.ctl.limit,BitVec.ult,TopBatch.Next.Layout.row,
      small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < g.m
  · obtain ⟨v,init,next,e,left,right⟩ := TopCombine.begin_right code.batch.combine here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    rw [ready.ctl.kids,show w g.kids + 112 = w (g.kids+112) from bv_ofNat_add _ _,
      TopBatch.word_read,ready.data.rightStart] at right
    have start : Cursor g v [] 0 0 :=
      ⟨ready.move (preserve e) e.mem,h.capacity,live,Nat.zero_le _,left.trans cur,right⟩
    have both := reg.trans e.regs (c := TopCombine.scratch) (fun _ e => e) (fun _ e => e)
    have same := e.mem.trans mem
    have first : Live g p m g.r v [] 0 0 := ⟨start,h.fields both same,le_rfl⟩
    have turns0 : turns g 0 0 = comparisons g := by
      unfold turns comparisons
      rw [Nat.sub_zero,Nat.sub_zero,← Nat.mul_succ,show (g.m-1).succ = g.m by omega]
    rw [setup,if_pos live,← turns0]
    exact ⟨v,st.trans init,both,same,run code next h.toBounds first⟩
  · have jump := TopCombine.end_left code.batch.combine here (by rw [test,decide_eq_false live])
    let v := u.setPC (loc b 351)
    have buf : Ready g v [] := ready.move (fun _ _ => rfl) rfl
    have regs : RegsPreserved TopCombine.scratch s v := reg
    rw [setup,if_neg live]
    exact ⟨v,st.trans jump,regs,mem,finish code rfl buf (h.fields regs mem) _⟩

#print axioms Input.initial
#print axioms begin_batch
end Alias29.U2752.HT3.Loop
