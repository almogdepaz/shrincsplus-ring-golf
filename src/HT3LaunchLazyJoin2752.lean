import HT3LaunchSecondInsert2752
import HT3LaunchEmptyRead2752

/-! Reusable return from a right child in lazy mode. Match the first
two live labels and insert into an empty nonroot parent. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s t u : MachineState}
  {node up dest l r : Word} {p : Nat}

/-- Inputs at resume. STEP one makes the left list's first record
the only candidate for the first right draw. -/
structure ReturningRight (m : Mode) (s : MachineState) (node l r : Word) : Prop where
  pc : s.pc = loc (seek m) 18
  mode : s.getReg .x7 = 0
  parent : field s 20 = node
  step : word s node 24 = 1
  sibling : word s (s.getReg .x4 ^^^ 64) 0 = l
  start : word s (s.getReg .x4) 0 = r
  equal : label s r = label s l
  drawn : Span (s.getReg .x4) 64
  other : Span (s.getReg .x4 ^^^ 64) 64
  frame : Span node 64
  left : Span l 32
  right : Span r 32

theorem ReturningRight.pair (a : ReturningRight m s node l r) :
    ∃ t, Steps m.image s 25 25 t ∧ SiblingPair m s t node l r := by
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨v,run,pc,keep,frame,draw,other,step,side,cursor⟩ :=
    resume code a.pc a.drawn (by rw [a.parent]; exact a.frame) a.other
  have read (q : Word) : v.getMem q = s.getMem q := congrFun keep.mem q
  rw [a.parent,a.step] at step side
  rw [first_eq,a.sibling] at cursor
  have d : FirstRight m v node l r := by
    refine ⟨pc,frame.trans a.parent,(keep.regs _ (by decide)).trans a.mode,
      step,side,cursor,?_,?_,?_,?_,?_,a.frame,a.left,a.right⟩
    · rw [draw,word,read]; exact a.start
    · rw [other,word,read]; exact a.sibling
    · rw [label,label,word,word,read,read]; exact a.equal
    · rw [draw]; exact a.drawn
    · rw [other]; exact a.other
  obtain ⟨t,test,b⟩ := d.pair
  refine ⟨t,run.trans test,b.pc,b.frame,b.mode,b.left,b.right,?_,b.cursor,
    fun q ne => (b.keep q ne).trans (read q),
    keep.regs.trans b.regs (fun _ h => h) (fun _ h => h)⟩
  rw [b.step,word,word,read]

/-- The table inputs refer to the state *before* resuming. The saved
CUR word cannot overlap the modulus address. -/
structure EmptyParent (s : MachineState) (node up dest : Word) (p : Nat) : Prop where
  ports : TopHash.Ports s
  nonroot : node ≠ s.getReg .x6
  start : word s node 0 = dest
  finish : word s node 4 = dest
  parent : word s node 20 = up
  modulus : word s up 12 = divisor p
  fit : Fits p
  nodeSpan : TopHash.Span node 64
  upSpan : TopHash.Span up 64
  space : TopHash.Span dest 32
  before : node.toNat + 64 ≤ dest.toNat
  upBefore : up.toNat + 64 ≤ dest.toNat
  apart : up + 8 ≠ node + 24

theorem EmptyParent.prepare (a : EmptyParent s node up dest p)
    (b : SiblingPair m s t node l r) (left : TopHash.Span l 16) (right : TopHash.Span r 16) :
    TopHash.PairReady t ∧ Matched.Table t 0 p ∧ TopHash.slot t = dest ∧ TopHash.parent t = up := by
  have ports := a.ports
  have input : TopHash.Ports t := ⟨(b.regs _ (by decide)).trans ports.mode,
    (b.regs _ (by decide)).trans ports.src,(b.regs _ (by decide)).trans ports.bytes,
    (b.regs _ (by decide)).trans ports.dst,(b.regs _ (by decide)).trans ports.radix⟩
  have ne (d : Word) (h : d ≠ 24) : node + d ≠ node + 24 :=
    fun e => h ((BitVec.add_right_inj _).mp e)
  have first : node ≠ node + 24 := by simp
  have start : TopHash.start t = dest := by
    rw [TopHash.start,b.frame,b.keep _ first]
    have base := a.start
    rw [← first_eq,TopSeek.first] at base
    exact base
  have slot : TopHash.slot t = dest := by
    rw [TopHash.slot,b.frame,b.keep _ first]
    have endEq := a.finish
    change (extractWord32 (s.getMem (node + 0#64)) 1).zeroExtend 64 = dest at endEq
    rw [BitVec.add_zero] at endEq
    exact endEq
  have parent : TopHash.parent t = up := by
    rw [TopHash.parent,b.frame,b.keep _ (ne _ (by decide))]
    exact a.parent
  have nodeFrame : TopHash.Span (t.getReg .x4) 64 := b.frame.symm ▸ a.nodeSpan
  refine ⟨⟨input,?_,nodeFrame,b.left.symm ▸ left,b.right.symm ▸ right⟩,
    ⟨⟨nodeFrame,parent.symm ▸ a.upSpan,slot.symm ▸ a.space,?_,?_⟩,?_,?_,?_,a.fit,?_⟩,slot,parent⟩
  · rw [b.frame,b.regs .x6 (by decide)]; exact a.nonroot
  · rw [b.frame,slot]; exact a.before
  · rw [parent,slot]; exact a.upBefore
  · rw [b.frame,start]; exact a.before
  · rw [start]; exact a.space.align
  · rw [start,slot]; rfl
  · rw [TopHash.modulus,parent,b.keep _ a.apart]
    exact a.modulus

/-- One matched return, from resume on a child to resume on its
parent, with the actual intermediate state exposed. -/
structure LazyJoin (m : Mode) (h : Hash) (s t u : MachineState)
    (node up dest l r : Word) (p : Nat) : Prop where
  pc : u.pc = loc (seek m) 18
  frame : u.getReg .x4 = node
  mode : u.getReg .x7 = 0
  parent : field u 20 = up
  step : word u node 24 = 1
  cursor : word u node 28 = l + 32
  tree : u.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ q : Word, q ≠ node → q ≠ node + 24 →
    (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) → (q.toNat < dest.toNat ∨ dest.toNat + 32 ≤ q.toNat) →
    u.getMem q = s.getMem q
  regs : RegsPreserved (scratch ++ Matched.changed) s u
  pair : SiblingPair m s t node l r
  matchRun : Steps m.image s 25 25 t
  run : Runs m h t u 47 194 1
  inserted : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 p
  update : EmptyUpdate t u dest l r (parentAnswer h t) p

theorem ReturningRight.insert (a : ReturningRight m s node l r) (e : EmptyParent s node up dest p)
    (left : TopHash.Span l 16) (right : TopHash.Span r 16) (h : Hash) :
    ∃ t u, Runs m h s u 72 219 1 ∧ LazyJoin m h s t u node up dest l r p := by
  obtain ⟨t,front,b⟩ := a.pair
  obtain ⟨ports,space,slot,parent⟩ := e.prepare b left right
  obtain ⟨u,run,pc,out⟩ := insert_empty b.pc b.mode ports space h
  have update := read_empty out slot b.left b.right ports.nodeFrame.lo
  have frame := (out.regs .x4 (by decide)).trans b.frame
  have low := e.nodeSpan.lo
  have high := e.nodeSpan.hi
  have before := e.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have read (d : Word) (lo : 0 < d.toNat) (hi : d.toNat < 64) :
      u.getMem (node+d) = t.getMem (node+d) := by
    have sum : (node+d).toNat = node.toNat + d.toNat := BitVec.toNat_add_of_lt (by omega)
    refine update.keep _ ?_ (.inr (by omega)) (.inl (by omega))
    rw [b.frame]
    intro eq
    rw [eq] at sum
    omega
  have cur := read 24 (by decide) (by decide)
  refine ⟨t,u,LeafAll.join (LeafAll.steps front) run,pc,frame,
    (out.regs _ (by decide)).trans b.mode,?_,?_,?_,?_,?_,
    b.regs.trans out.regs (by decide) (by decide),b,front,run,out,update⟩
  · rw [field,frame]
    change (extractWord32 (u.getMem (node+16)) 1).zeroExtend 64 = up
    rw [read 16 (by decide) (by decide)]
    rw [TopHash.parent,b.frame] at parent
    exact parent
  · change (extractWord32 (u.getMem (node+24)) 0).zeroExtend 64 = 1
    rw [cur]; exact b.step.trans a.step
  · change (extractWord32 (u.getMem (node+24)) 1).zeroExtend 64 = _
    rw [cur]; exact b.cursor
  · exact update.tree.trans (b.keep _ (e.nodeSpan.ne 24 0x2008 (by decide) (by decide)).symm)
  · intro q ne cur away far
    exact (update.keep q (by rw [b.frame]; exact ne) away far).trans (b.keep q cur)

#print axioms ReturningRight.pair
#print axioms EmptyParent.prepare
#print axioms ReturningRight.insert
end Alias29.U2752.HT3.Launch
