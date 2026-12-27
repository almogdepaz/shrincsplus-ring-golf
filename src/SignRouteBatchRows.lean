import SignRouteBatchData

/-! Initialize both pointer lists, open each row, and advance
to the next left child only after the right list is exhausted. -/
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

theorem opened (g : Grid p l d) (start : Started l d s) :
    ∃ t, Steps image s 4 4 t ∧ Transfer s t ∧ Left l d t := by
  have child : TopCombine.child s = 0x92080 := by
    rw [TopCombine.child,start.node,start.heap.read_eq (by decide),g.child]
  obtain ⟨t,run,pc,k,h,base',a,b⟩ := TopCombine.enter_shared (flow l) start.pc
    (by rw [start.node]; unfold TopCombine.span; decide)
    (by rw [child]; unfold TopCombine.span; decide)
  rw [child,start.heap.read_eq (by decide)] at a b
  exact ⟨t,run,keep_transfer k,⟨⟨start.toState.keep k,h,base'.trans child,b⟩,pc,
    by rw [a]; exact g.rows.first⟩⟩

theorem next_row (g : Grid p l d) (r : Left l d s)
    (more : TopCombine.leftMore s = true) :
    ∃ t, Steps image s 2 2 t ∧ Transfer s t ∧ Inner l d t ∧
      t.getReg .x29 = s.getReg .x29 := by
  obtain ⟨t,run,pc,k,cur,q⟩ := TopCombine.begin_right_shared (flow l) r.pc more
    (by rw [r.kids]; unfold TopCombine.span; decide)
  rw [TopCombine.leftMore,r.limit,BitVec.ult,decide_eq_true_eq] at more
  rw [r.kids,r.heap.read_eq (by decide)] at q
  refine ⟨t,run,keep_transfer k.toKept,⟨r.toColumn.keep k,pc,?_,?_⟩,cur⟩
  · rw [cur]
    exact ⟨r.rowPos,more⟩
  · rw [q]
    exact g.cols.first

theorem next_left (g : Grid p l d) (r : Inner l d s)
    (last : TopCombine.rightMore s = false) :
    ∃ t, Steps image s 4 4 t ∧ Transfer s t ∧ Left l d t ∧
      (t.getReg .x29).toNat = (s.getReg .x29).toNat+4 := by
  obtain ⟨t,run,pc,k,cur⟩ := TopCombine.end_right_shared (flow l) r.pc
    (by rw [r.kids]; unfold TopCombine.span; decide) last
  obtain ⟨eq,pos⟩ := r.rowPos.plus g.rows
  exact ⟨t,run,keep_transfer k.toKept,⟨r.toColumn.keep k,pc,by rw [cur]; exact pos⟩,
    (congrArg BitVec.toNat cur).trans eq⟩

theorem missed (r : Left l d s) (last : TopCombine.leftMore s = false) :
    ∃ t, Steps image s 2 2 t ∧ Transfer s t ∧ Stop p l t ∧
      ∀ u, Again h l t u → False := by
  have done := TopCombine.end_left_shared (flow l) r.pc last
  have root := r.node.trans r.root.symm
  obtain ⟨t,run,pc,mem⟩ : ∃ t, Steps image s 2 2 t ∧ t.pc = (parent l).pc 55 ∧
      t = s.setPC ((parent l).pc 55) := by
    have jump := OwnerBatch.root_miss (.lower (LowerFrames.site l))
      (s := s.setPC (atPC l 351)) OwnerLoop.at_filter root
    refine ⟨_,done.trans jump,?_,?_⟩
    all_goals cases l <;> rfl
  have ne : t.pc ≠ (parent l).base := by rw [pc]; cases l <;> decide
  refine ⟨t,run,?_,⟨?_,.inl pc,fun eq => (ne eq).elim,fun eq => (ne eq).elim⟩,?_⟩
  · rw [mem]; exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  · rw [mem]; exact r.ctrl
  · intro u again
    exact ne again.atOffer

#print axioms opened
#print axioms next_left
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
