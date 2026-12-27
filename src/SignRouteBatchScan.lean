import SignRouteBatchRows

/-! One right-list comparison and either resumption or transfer to the
offer. A decline restores both list cursors and the heap data. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (read Kept Valid Row Outer leftMore rightMore pointed)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1700000

variable {l : Layer} {s t u : MachineState} {p : Place} {h : Hash} {x y : Word}

variable {d : MachineState}

def Reached (h : Hash) (p : Place) (l : Layer) (d s : MachineState) :=
  ∃ t, RingRows.Run h s t 0 ∧ Transfer s t ∧ Stop p l t ∧
    ∀ u, Again h l t u → Inner l d u

theorem chain (a : Transfer s t) (b : Transfer t u) : Transfer s u :=
  ⟨b.base.trans a.base,b.saved.trans a.saved,b.count.trans a.count,a.frame.trans b.frame⟩

theorem Reached.pre {n : Nat} (a : Reached h p l d t) (e : Steps image s n n t)
    (w : Transfer s t) : Reached h p l d s := by
  obtain ⟨u,run,tr,stop,next⟩ := a
  exact ⟨u,(RingRows.Run.steps e).trans run,chain w tr,stop,next⟩

theorem resume_inner (r : Column d s)
    (rows : LiveAt (left d) (leftEnd d) (s.getReg .x29))
    (cols : Pos (right d) (rightEnd d) (s.getReg .x31))
    (out : LowerCall.Right l s t) : Inner l d t := by
  have same := out.snapshot
  have a : t.getReg .x29 = s.getReg .x29 := congrArg Snapshot.r29 same
  have b : t.getReg .x31 = s.getReg .x31 := congrArg Snapshot.r31 same
  exact ⟨⟨⟨out.ctrl,(congrArg Snapshot.node same).trans r.node,
    (congrArg Snapshot.root same).trans r.root,fun x hx => (out.heap hx).trans (r.heap x hx)⟩,
    (congrArg Snapshot.pass same).trans r.mode,(congrArg Snapshot.last same).trans r.kids,
    (congrArg Snapshot.r30 same).trans r.limit⟩,out.pc.trans OwnerLoop.at_compare.symm,
    by rw [a]; exact rows,by rw [b]; exact cols⟩

theorem Inner.live (r : Inner l d s) (more : rightMore s = true) :
    LiveAt (right d) (rightEnd d) (s.getReg .x31) := by
  rw [rightMore,r.kids,r.heap.read_eq (by decide),BitVec.ult,decide_eq_true_eq] at more
  exact ⟨r.colPos,more⟩

private theorem span_of_entry (e : Entry x) : TopCombine.span x 32 := by
  unfold Entry at e
  unfold TopCombine.span MEMORY_BYTES
  omega

/-- A label mismatch or a pair already processed in the first pass
advances the right cursor. A fresh match stops immediately for the
callback, which can resume at precisely the same advanced cursor. -/
theorem compare (g : Grid p l d) (r : Inner l d s) (more : rightMore s = true) :
    Reached h p l d s ∨ ∃ t k, Steps image s k k t ∧ Transfer s t ∧ Inner l d t ∧
      (t.getReg .x31).toNat = (s.getReg .x31).toNat + 4 ∧ t.getReg .x29 = s.getReg .x29 := by
  have q := r.live more
  obtain ⟨advance,pos⟩ := q.plus g.cols
  have a : pointed s .x29 = read d (s.getReg .x29) := by
    rw [pointed,show s.getReg .x29 + 0 = s.getReg .x29 from BitVec.add_zero _,
      r.heap.read_eq (.inr (g.rows.low.trans r.rowPos.1.low))]
  have b : pointed s .x31 = read d (s.getReg .x31) := by
    rw [pointed,show s.getReg .x31 + 0 = s.getReg .x31 from BitVec.add_zero _,
      r.heap.read_eq (.inr (g.cols.low.trans q.1.low))]
  have pair := And.intro (g.leftSlot _ r.rowPos) (g.rightSlot _ q)
  have valid : Valid s := ⟨r.rowPos.span g.rows,q.span g.cols,
    by rw [a]; exact span_of_entry pair.1,by rw [b]; exact span_of_entry pair.2⟩
  obtain ⟨u,e,pc,k,cur,x17,x18⟩ := TopCombine.compare_shared (flow l) r.pc
    (by rw [r.kids]; unfold TopCombine.span; decide) more valid
  have tr := keep_transfer k.toKept
  have col := r.toColumn.keep k.toOuter
  have rows : LiveAt (left d) (leftEnd d) (u.getReg .x29) := by rw [k.left]; exact r.rowPos
  have cols : Pos (right d) (rightEnd d) (u.getReg .x31) := by rw [cur]; exact pos
  have inc := (congrArg BitVec.toNat cur).trans advance
  split at pc
  · exact .inr ⟨u,8,e,tr,⟨col,pc,rows,cols⟩,inc,k.left⟩
  have paired : Pair (regs u) := by
    change Entry (u.getReg .x17) ∧ Entry (u.getReg .x18)
    rw [x17,x18,a,b]
    exact pair
  have eqpc : u.pc = loc (seekPC l) (matchedIndex (seekPC l)+93) := by
    rw [pc]; cases l <;> rfl
  obtain ⟨t,jump,w,keep,mem,old|ready⟩ := equal_root eqpc (col.node.trans col.root.symm)
    col.ctrl (by rw [col.root]; unfold Span; decide) (by rw [col.kids]; unfold Span; decide) paired
  · have out : LowerCall.Right l u t := ⟨old.2,(keep _ (by decide)).trans col.ctrl,
      batch_regs keep,w.frame,fun x _ _ => congrFun mem x⟩
    exact .inr ⟨t,_,e.trans jump,chain tr w,resume_inner col rows cols out,
      by rw [keep .x31 (by decide)]; exact inc,(keep .x29 (by decide)).trans k.left⟩
  obtain ⟨pairs,path⟩ := col.heap.trail (g.paths _ _ r.rowPos q) (x17.trans a) (x18.trans b)
  refine .inl ⟨t,.steps (e.trans jump),chain tr w,ready.2.stop (fun _ _ =>
    ⟨pairs,path.test keep mem⟩),?_⟩
  intro next again
  exact resume_inner col rows cols (again_right (by rw [col.mode]; decide) keep mem again).1

#print axioms compare
#print axioms resume_inner
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
