import HT3LaunchLazyRow2752

/-! Resume at a nonroot parent or seek with a live CUR. Both paths
load the same draw and scan just the unconsumed partner suffix. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {u p y : MachineState} {a : Draw} {k : Nat}

/-- The overhead includes loading the drawn label. -/
def Entry (m : Mode) (u : MachineState) (a : Draw) (k : Nat) : Prop :=
  (k = 16 ∧ u.pc = loc (seek m) 18 ∧ u.getReg .x4 = addr a.child ∧
    field u 20 = addr a.j ∧ a.seen = 0) ∨
  (k = 25 ∧ u.pc = seek m ∧ u.getReg .x4 = addr a.j ∧ DrawRow u a.j ∧
    word u (addr a.j) 28 = a.cursor)

structure AtRange (m : Mode) (u p : MachineState) (a : Draw) : Prop extends Kept u p where
  pc : p.pc = loc (seek m) 24
  frame : p.getReg .x4 = addr a.j
  draw : p.getReg .x9 = addr a.child
  opp : p.getReg .x8 = addr a.sibling
  step : p.getReg .x13 = BitVec.ofNat 64 a.step
  bit : p.getReg .x14 = a.bit
  cursor : p.getReg .x16 = a.cursor

private theorem children (j : Nat) (bound : j < 412) :
    addr (2*j) ≠ 0 ∧ addr (2*j) + 64 = addr (2*j+1) := by
  have l := Frames.addr_nat (j := 2*j) (by omega)
  have r := Frames.addr_nat (j := 2*j+1) (by omega)
  have num : (64 : Word).toNat = 64 := rfl
  constructor
  · intro e
    rw [e] at l
    change 0 = _ at l
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega

theorem Entry.range (e : Entry m u a k) (l : Layout u a) :
    ∃ p, Steps m.image u (k-10) (k-10) p ∧ AtRange m u p a := by
  have code := seek_code m
  obtain ⟨node,drawn,sibling⟩ := l.frames
  rcases e with ⟨rfl,pc,frame,parent,zero⟩ | ⟨rfl,pc,frame,row,cur⟩
  · have sib : u.getReg .x4 ^^^ 64 = addr a.sibling := by
      rw [frame,Draw.child,Draw.sibling]
      split
      · exact (siblings ⟨a.j,l.hi⟩).2
      · exact (siblings ⟨a.j,l.hi⟩).1
    obtain ⟨p,up,here,kept,f,draw,other,step,bit,cursor⟩ :=
      resume code pc (frame.symm ▸ drawn) (parent.symm ▸ node) (sib.symm ▸ sibling)
    rw [parent,l.step] at step bit
    rw [sib,first_eq,l.start] at cursor
    exact ⟨p,up,kept,here,f.trans parent,draw.trans frame,other.trans sib,step,bit.trans l.side,
      by rw [Draw.cursor,zero,Nat.mul_zero,BitVec.add_zero]; exact cursor⟩
  obtain ⟨inner,succ⟩ := children a.j l.hi
  have nr : root u = false := by rw [root,frame]; exact beq_eq_false_iff_ne.mpr row.nonroot
  have free : full u = false := by rw [full,field,field,frame,row.room]; rfl
  have branch : tip u = false := by rw [tip,field,frame,row.left]; exact beq_eq_false_iff_ne.mpr inner
  obtain ⟨t,visit,here,f,keep⟩ := TopSeek.seek code pc (frame.symm ▸ node)
  simp only [seekPC,seekCost,nr,free,branch,Bool.false_eq_true,if_false] at visit here
  have same (i : Nat) : field t i = word u (addr a.j) i := by
    rw [field,f,frame,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  obtain ⟨p,run,next,c⟩ := TopSeek.join code here (by rw [f,frame]; exact node)
  have pending : TopSeek.live t = true := by rw [TopSeek.live,same,cur]; exact bne_iff_ne.mpr l.cursor_ne
  have base := c.frame
  simp only [joinCost,joinPC,pending,Bool.true_or,if_true] at run next base
  refine ⟨p,visit.trans run,keep.trans c.toKept,next,base.trans (f.trans frame),?_,?_,
    by rw [c.step,same,l.step],by rw [c.bit,same,l.step,l.side],by rw [c.cursor,same,cur]⟩
  · rw [c.drawn,TopSeek.draw,same,same,row.left,l.step,TopSeek.offset,l.side,Draw.bit,Draw.child]
    split
    · exact succ
    · exact BitVec.add_zero _
  · rw [c.partner,TopSeek.other,same,same,row.left,l.step,TopSeek.offset,l.side,Draw.bit,Draw.sibling]
    split
    · exact BitVec.add_zero _
    · exact succ

structure AtScan (m : Mode) (u y : MachineState) (a : Draw) : Prop extends Kept u y where
  pc : y.pc = loc (seek m) 39
  frame : y.getReg .x4 = addr a.j
  step : y.getReg .x13 = BitVec.ofNat 64 a.step
  bit : y.getReg .x14 = a.bit
  cursor : y.getReg .x16 = a.cursor
  draw : y.getReg .x20 = a.drawn
  key : y.getReg .x21 = label u a.drawn
  last : y.getReg .x22 = a.partner a.remaining

theorem Entry.scan (e : Entry m u a k) (l : Layout u a) :
    ∃ y, Steps m.image u k k y ∧ AtScan m u y a := by
  obtain ⟨p,front,b⟩ := e.range l
  have code := seek_code m
  obtain ⟨_,drawn,sibling⟩ := l.frames
  have lazy : batch p = false := by rw [batch,b.regs _ (by decide),l.mode]; rfl
  obtain ⟨x,row,here,r⟩ := TopSeek.range code b.pc (by rw [b.opp]; exact sibling)
    (by rw [b.draw]; exact drawn)
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row here
  have off : displacement p = BitVec.ofNat 64 (32*a.k) := by
    rw [displacement,b.step,l.offset]
  have ptr : x.getReg .x20 = a.drawn := by
    rw [r.drawPtr,current,startAt,first_eq,b.draw,off,word,MachineState.getMem,b.mem]
    exact l.draw
  have stop : x.getReg .x22 = a.partner a.remaining := by
    rw [r.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,b.opp,off,b.bit,l.last,← l.start,
      word,word,MachineState.getMem,MachineState.getMem,b.mem]
  obtain ⟨y,load,test,copy,frame,step,bit,cursor,draw,key,last⟩ :=
    TopSeek.scan code here (by rw [ptr]; exact ⟨l.valid.2.2,(slot_span l.valid).hi⟩)
  have price : k - 10 + 9 + 1 = k := by
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  refine ⟨y,((front.trans row).trans load).of_eq price price,
    (b.toKept.trans r.toKept).trans copy,test,frame.trans (r.frame.trans b.frame),
    step.trans (r.step.trans b.step),bit.trans (r.side.trans b.bit),
    cursor.trans (r.cursor.trans b.cursor),draw.trans ptr,?_,last.trans stop⟩
  rw [key,ptr,label,label,word,word,MachineState.getMem,MachineState.getMem,r.mem,b.mem]

#print axioms Entry.range
#print axioms Entry.scan
end Alias29.U2752.HT3.Launch.Group.Lazy
