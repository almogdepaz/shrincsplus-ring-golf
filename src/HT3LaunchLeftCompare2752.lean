import HT3LaunchDrain2752
import HT3LaunchGroupSide2752

/-! Lazy return after a second left record. STEP two draws slot one
on the left and compares it against just slot zero on the right. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {u v : MachineState}
  {j : Nat} {d r : Word}

/-- The input at resume. The drawn address is already the second left slot. -/
structure LeftReturn (m : Mode) (u : MachineState) (j : Nat) (d r : Word) : Prop where
  pc : u.pc = loc (seek m) 18
  mode : u.getReg .x7 = 0
  frame : u.getReg .x4 = addr (2*j)
  parent : field u 20 = addr j
  step : word u (addr j) 24 = 2
  drawn : word u (addr (2*j)) 0 + 32 = d
  other : word u (addr (2*j+1)) 0 = r
  left : slotOK d
  right : slotOK r
  bounds : 2 ≤ j ∧ j < 412

/-- The even draw saves the cursor in the right list. A miss
increments STEP and clears CUR at the same cost. -/
structure LeftCompared (m : Mode) (u v : MachineState) (j : Nat) (d r : Word) : Prop where
  frame : v.getReg .x4 = addr j
  mode : v.getReg .x7 = 0
  regs : RegsPreserved scratch u v
  keep : ∀ q, q ≠ addr j+24 → v.getMem q = u.getMem q
  outcome :
    (label u d = label u r ∧ v.pc = loc (seek m) 99 ∧ v.getReg .x17 = d ∧ v.getReg .x18 = r ∧
      word v (addr j) 24 = 2 ∧ word v (addr j) 28 = r+32) ∨
    (label u d ≠ label u r ∧ v.pc = seek m ∧ word v (addr j) 24 = 3 ∧ word v (addr j) 28 = 0)

theorem LeftReturn.compare (a : LeftReturn m u j d r) :
    ∃ v, Steps m.image u 25 25 v ∧ LeftCompared m u v j d r := by
  have code := seek_code m
  obtain ⟨lo,hi⟩ := a.bounds
  have span (k : Nat) (l : 1 ≤ k) (h : k < 824) : Span (addr k) 64 :=
    ⟨(frame_bounds l h).1.align,(frame_bounds l h).1.hi⟩
  have node := span j (by omega) (by omega)
  have sib : u.getReg .x4 ^^^ 64 = addr (2*j+1) := by
    rw [a.frame]; exact (siblings ⟨j,hi⟩).1
  have left : Span d 32 := ⟨a.left.2.2,(slot_span a.left).hi⟩
  have right : Span r 32 := ⟨a.right.2.2,(slot_span a.right).hi⟩
  have child : Span (u.getReg .x4) 64 := by rw [a.frame]; exact span _ (by omega) (by omega)
  have other : Span (u.getReg .x4 ^^^ 64) 64 := by rw [sib]; exact span _ (by omega) (by omega)
  obtain ⟨p,up,pc,old,frame,draw,opp,step,side,cursor⟩ :=
    resume code a.pc child (by rw [a.parent]; exact node) other
  rw [a.parent,a.step] at step side
  rw [sib,first_eq,a.other] at cursor
  have lazy : batch p = false := by rw [batch,old.regs _ (by decide),a.mode]; rfl
  obtain ⟨x,row,here,b⟩ := TopSeek.range code pc (by rw [opp]; exact other) (by rw [draw]; exact child)
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row here
  have offset : displacement p = 32#64 := by rw [displacement,step]; rfl
  have pos : x.getReg .x20 = d := by
    rw [b.drawPtr,current,startAt,first_eq,draw,a.frame,offset,word,MachineState.getMem,old.mem]
    exact a.drawn
  have stop : x.getReg .x22 = r+32 := by
    rw [b.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,opp,sib,offset,side,word,MachineState.getMem,old.mem]
    rw [show TopSeek.side 2 <<< (5 : Nat) = 0#64 from rfl,BitVec.add_zero]
    exact congrArg (· + (32 : Word)) a.other
  obtain ⟨y,load,test,copy,yp,st,bit,cur,drawPtr,key,last⟩ := scan code here (by rw [pos]; exact left)
  have frameEq := yp.trans (b.frame.trans (frame.trans a.parent))
  have count := st.trans (b.step.trans step)
  have base := cur.trans (b.cursor.trans cursor)
  have bound := last.trans stop
  have first : slot y 0 = r := by rw [slot,base]; exact BitVec.add_zero _
  have endEq : slot y 1 = r+32 := by rw [slot,base]; rfl
  have kept := (old.trans b.toKept).trans copy
  have lim := a.right.2.1
  have sum : (r+32).toNat = r.toNat+32 := by
    have n : (32 : Word).toNat = 32 := rfl
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have present : Present y 0 := by
    rw [Present,first,bound]
    refine ⟨?_,right⟩
    rw [BitVec.ult,decide_eq_true_eq,sum]; omega
  have same : y.getReg .x21 = label y (slot y 0) ↔ label u d = label u r := by
    rw [key,pos,first,label,label,word,word,MachineState.getMem,MachineState.getMem,
      kept.mem,b.mem,old.mem]
    rfl
  have run := (up.trans row).trans load
  by_cases hit : label u d = label u r
  · obtain ⟨v,tail,here,out,lft,rgt⟩ := found code test (by rw [frameEq]; exact node)
      (n := 0) (fun _ h => by omega) present (same.mpr hit)
    rw [bit,b.side,side,first,drawPtr,pos] at lft rgt
    have stored := out.stored
    rw [stateAddr,frameEq,first] at stored
    have regs : RegsPreserved scratch u v := kept.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
    refine ⟨v,run.trans tail,out.frame.trans frameEq,(regs _ (by decide)).trans a.mode,
      regs,?_,.inl ⟨hit,here,lft,rgt,?_,?_⟩⟩
    · intro q ne
      exact (out.keep q (by rw [stateAddr,frameEq]; exact ne)).trans (congrFun kept.mem q)
    · change (extractWord32 (v.getMem (addr j+24)) 0).zeroExtend 64 = 2
      rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,kept.mem]
      exact a.step
    · change (extractWord32 (v.getMem (addr j+24)) 1).zeroExtend 64 = _
      rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,sum]
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have skipped : Skipped y 1 := by
    intro i h
    have eq : i = 0 := by omega
    subst i
    exact ⟨present,fun e => hit (same.mp e)⟩
  obtain ⟨v,tail,here,out,_⟩ := exhausted_range code test (by rw [frameEq]; exact node)
    skipped (by rw [endEq,bound]; simp [BitVec.ult])
  have stored := out.stored
  rw [stateAddr,frameEq,incWord,count] at stored
  have regs : RegsPreserved scratch u v :=
    kept.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
  refine ⟨v,run.trans tail,out.frame.trans frameEq,(regs _ (by decide)).trans a.mode,
    regs,?_,.inr ⟨hit,here,?_,?_⟩⟩
  · intro q ne
    exact (out.keep q (by rw [stateAddr,frameEq]; exact ne)).trans (congrFun kept.mem q)
  · change (extractWord32 (v.getMem (addr j+24)) 0).zeroExtend 64 = 3
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]; rfl
  · change (extractWord32 (v.getMem (addr j+24)) 1).zeroExtend 64 = 0
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl

#print axioms LeftReturn.compare
end Alias29.U2752.HT3.Launch.Group
