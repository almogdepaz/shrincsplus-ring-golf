import TopSeekZero

/-! At STEP one in lazy mode, the newly completed right record
has exactly one partner. Matching labels select the first pair. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

variable {im : Image} {b p l r : Word} {u v : MachineState} {i : Nat}

structure AfterOne (p l r : Word) (u v : MachineState) : Prop where
  frame : v.getReg .x4 = p
  mode : v.getReg .x7 = 0
  left : v.getReg .x17 = l
  right : v.getReg .x18 = r
  step : word v p 24 = 1
  cursor : word v p 28 = l + 32
  keep : ∀ q, q ≠ p + 24 → v.getMem q = u.getMem q
  regs : RegsPreserved scratch u v

/-- The parent stores the incremented partner cursor. The entire
draw, comparison and branch to matched cost 25 ordinary cycles. -/
theorem Shared.one_draw (c : Shared im b) (matchAt : Matched im b i)
    (pc : u.pc = loc b 18) (mode : u.getReg .x7 = 0)
    (parent : field u 20 = p) (step : word u p 24 = 1)
    (childOK : Span (u.getReg .x4) 64) (parOK : Span p 64)
    (sibOK : Span (u.getReg .x4 ^^^ 64) 64)
    (left : first u (u.getReg .x4 ^^^ 64) = l) (right : first u (u.getReg .x4) = r)
    (leftOK : Span l 32) (rightOK : Span r 32) (eq : label u r = label u l) :
    ∃ v, Steps im u 25 25 v ∧ v.pc = loc b i ∧ AfterOne p l r u v := by
  obtain ⟨a,up,atRow,old,atParent,child,sib,count,which,cur⟩ :=
    c.resume pc childOK (by rw [parent]; exact parOK) sibOK
  rw [parent,step] at count which
  have base := atParent.trans parent
  have idle : a.getReg .x7 = 0 := (old.regs _ (by decide)).trans mode
  have read (q : Word) : first a q = first u q := by
    rw [first,first,MachineState.getMem,old.mem]; rfl
  obtain ⟨x,row,atScan,draw⟩ := c.range atRow
    (by rw [sib]; exact sibOK) (by rw [child]; exact childOK)
  have lazy : batch a = false := by rw [batch,idle]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have ptr : x.getReg .x20 = r := by
    rw [draw.drawPtr,current,startAt,child,read,right,displacement,count]
    exact BitVec.add_zero _
  have stop : x.getReg .x22 = l + 32 := by
    rw [draw.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,sib,read,left,displacement,count,which]
    change l + 0#64 + 32 = l + 32
    rw [BitVec.add_zero]
  obtain ⟨y,load,atTest,copy,node,_,order,cursor,drawn,key,last⟩ :=
    c.scan atScan (by rw [ptr]; exact rightOK)
  have py := node.trans (draw.frame.trans base)
  have slot0 : slot y 0 = l := by
    rw [slot,cursor,draw.cursor,cur,left]
    exact BitVec.add_zero _
  have bound := leftOK.2
  have small : MEMORY_BYTES < 2^32 := by decide
  have add : (l + 32).toNat = l.toNat + 32 := by
    rw [BitVec.toNat_add_of_lt (by change l.toNat + 32 < 2^64; omega)]
    rfl
  have present : Present y 0 := by
    rw [Present,slot0,last,stop,BitVec.ult,add]
    exact ⟨by simp,leftOK⟩
  have prior := old.trans draw.toRow.toKept
  have kept := prior.trans copy
  have same : y.getReg .x21 = label y (slot y 0) := by
    rw [key,ptr,slot0]
    unfold label word
    simp only [MachineState.getMem,prior.mem,kept.mem]
    exact eq
  obtain ⟨v,go,here,save,lo,hi⟩ := c.found matchAt atTest
    (by rw [py]; exact parOK) (fun _ h => by omega) present same
  rw [slot0,order,draw.side,which,drawn,ptr,if_pos (by decide)] at lo hi
  have regs : RegsPreserved scratch u v :=
    kept.regs.trans save.regs (fun _ hx => hx) (fun _ hx => hx)
  have stored := save.stored
  rw [stateAddr,py,slot0] at stored
  refine ⟨_,((up.trans row).trans load).trans go,here,save.frame.trans py,
    (regs _ (by decide)).trans mode,lo,hi,?_,?_,?_,regs⟩
  · change (extractWord32 (v.getMem (p+24)) 0).zeroExtend 64 = 1
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      show y.getMem (p+24) = u.getMem (p+24) from congrFun kept.mem _]
    exact step
  · change (extractWord32 (v.getMem (p+24)) 1).zeroExtend 64 = l + 32
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth,add]
    omega
  · intro q ne
    exact (save.keep q (by rw [stateAddr,py]; exact ne)).trans (congrFun kept.mem q)

#print axioms Shared.one_draw
end Alias29.U2752.TopSeek
