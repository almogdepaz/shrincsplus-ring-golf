import HT3LaunchLazyJoin2752
import HT3LaunchSecondLoaded2752

/-! Recover the pending left record of frame 128 from the first
insertion trace, across both tips of the right subtree. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {k : Nat}

def leftWords : List Word := [0x48f450,0x48f450+8,0x48f450+16,0x48f450+24]

/-- STEP and CUR come from the first ascent. The sibling record
comes from the earlier fixed-HASH insertion on the same run. -/
structure Pending128 (m : Mode) (h : Hash) (s u : MachineState) : Prop where
  step : word u (addr 128) 24 = 1
  cursor : word u (addr 128) 28 = 0
  start : word u (addr 256) 0 = 0x48f450
  finish : (extractWord32 (u.getMem (addr 256)) 1).toNat = 0x48f470
  record : ∃ t i, Runs m h s t (105+i) (252+i) 1 ∧ i ≤ 14 ∧ FirstPair m s t ∧
    JoinedRecord u 0x48f450 0x4bbb50 0x4bbcb8 (parentAnswer h t) 1

theorem FirstAscent.pending (a : FirstAscent m h s u) : Pending128 m h s u := by
  obtain ⟨v,first,frame,_,back⟩ := a.trace
  obtain ⟨t,i,_,path,le,pair,_,_,out⟩ := first.trace
  have start : TopHash.start v = 0x48f450 := by
    rw [TopHash.start,frame.frame]
    exact frame.start
  have slot := (empty_slot out).trans start
  have data := read_empty out slot pair.left pair.right (by rw [pair.frame]; decide)
  refine ⟨a.step,a.cursor,?_,?_,t,i,path,le,pair,data.record.move ?_⟩
  · rw [word,back.keep _ (by decide)]; exact frame.start
  · have last := data.finish
    rw [TopHash.slot,frame.frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at last
    rw [back.keep _ (by decide)]; exact last
  · intro q hq
    apply back.keep
    rintro rfl
    exact absurd hq (by decide)

theorem Pending128.move (a : Pending128 m h s u)
    (keep : ∀ q ∈ (addr 128 + 24) :: addr 256 :: leftWords, v.getMem q = u.getMem q) :
    Pending128 m h s v := by
  obtain ⟨t,i,path,le,pair,record⟩ := a.record
  have same := keep (addr 128 + 24) (by decide)
  have base := keep (addr 256) (by decide)
  refine ⟨?_,?_,?_,?_,t,i,path,le,pair,record.move ?_⟩
  · change (extractWord32 (v.getMem (addr 128 + 24)) 0).zeroExtend 64 = _
    rw [same]; exact a.step
  · change (extractWord32 (v.getMem (addr 128 + 24)) 1).zeroExtend 64 = _
    rw [same]; exact a.cursor
  · rw [← first_eq,first,base]; exact a.start
  · rw [base]; exact a.finish
  · intro q hq
    exact keep q (.tail _ (.tail _ hq))

theorem FourthSeek.pending (a : FourthSeek m h s v k) : Pending128 m h s v := by
  obtain ⟨x,u,w,_,_,_,_,_,_,third,_,entry,_,back,_,down⟩ := a.trace
  obtain ⟨y,asc,_,desc⟩ := third.path
  apply asc.pending.move
  intro q hq
  have safe : q ≠ addr 514 ∧ q ≠ addr 257 + 24 ∧ 0x2060 ≤ q.toNat ∧ q.toNat < 0x4bbe20 := by
    simp only [leftWords,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (congrFun down.mem q).trans ((back.keep q safe.1 safe.2.1).trans
    ((entry.keep q (.inr safe.2.2.1) (.inl safe.2.2.2)).trans (congrFun desc.mem q)))

theorem SecondInsertion.pending (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k) :
    Pending128 m h s u := by
  apply a.pending.move
  intro q hq
  have safe : fourthSafe q ∧ q ≠ addr 257 ∧ q.toNat < 0x48f7f8 := by
    simp only [leftWords,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold fourthSafe <;> decide
  exact b.keep q safe.1 safe.2.1 (.inl safe.2.2)

/-- The actual source state at resume already forces a match.
Both child records used frame 128's modulus, which is one. -/
theorem SecondInsertion.returning (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k) :
    ReturningRight m u (addr 128) 0x48f450 0x48f7f8 := by
  have src := b.pending a
  obtain ⟨_,_,_,_,_,left⟩ := src.record
  have right := (read_empty b.inserted b.table.slot b.pair.left b.pair.right
    b.table.ready.nodeFrame.lo).record
  refine ⟨b.pc,b.mode,b.parent,src.step,?_,?_,right.zero.trans left.zero.symm,?_,?_,?_,?_,?_⟩
  · rw [b.frame]; exact src.start
  · rw [b.frame]; exact b.start
  · rw [b.frame]; unfold Span; decide
  · rw [b.frame]; unfold Span; decide
  all_goals unfold Span; decide

#print axioms FirstAscent.pending
#print axioms Pending128.move
#print axioms FourthSeek.pending
#print axioms SecondInsertion.pending
#print axioms SecondInsertion.returning
end Alias29.U2752.HT3.Launch
