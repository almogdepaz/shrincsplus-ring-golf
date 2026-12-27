import HT3LaunchGroupFour2752

/-! Instantiate the four-tip iteration at frame 516. The record in
frame 128 survives the entire right subtree rooted at frame 129. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp : Word}

def slots129 : Addresses :=
  ⟨0x4bc0f0,0x4bc258,0x4bc3c0,0x4bc528,0x48fba0,0x48ff48,0x3c5790⟩

theorem layout129 : groupOK changes516 129 slots129 16 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (unfold pairOK; refine ⟨?_,?_,?_,?_,?_,?_,?_⟩)
  all_goals
    try simp only [canCross,tipAt,emptyAt,slotOK,survives,openRow,untouched,Fits,
      List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel

theorem run129 (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x, Runs m h v x 639 1668 7 ∧ FourRun m h s v x changes516 129 slots129 16 :=
  run_four a.toSeeking root layout129


/-- The left record is the one produced before the seek on 516.
The right record is the output of this iteration. -/
structure Ready64 (m : Mode) (h : Hash) (s t u v x : MachineState) : Prop where
  seek : FifthSeek m h s t u v
  run : Runs m h v x 639 1668 7
  group : FourRun m h s v x changes516 129 slots129 16
  pending : Waiting x 64 0x3c3030 (label v 0x3c3030)
  records : ∃ w a b c, Insert128 m h s t u w a ∧
    LazyJoin m h b c x (addr 129) (addr 64) 0x3c5790 0x48fba0 0x48ff48 16 ∧
    JoinedRecord x 0x3c3030 0x48f450 0x48f7f8 (parentAnswer h w) 16 ∧
    JoinedRecord x 0x3c5790 0x48fba0 0x48ff48 (parentAnswer h c) 16

theorem ready64 (a : FifthSeek m h s t u v) (root : Loaded m h seed ra sp s) :
    ∃ x, Ready64 m h s t u v x := by
  obtain ⟨z,run,g⟩ := run129 a root
  have source : Waiting v 64 0x3c3030 (label v 0x3c3030) :=
    ⟨a.step64,a.start,rfl,by unfold slotOK; decide⟩
  have pending := source.move g.preserved (by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> decide)
  obtain ⟨w,x,_,_,_,_,earlier,_,_,_,_,_,_,_,_,_,left⟩ := a.trace
  obtain ⟨_,_,_,b,c,_,_,_,_,_,_,_,_,_,_,last⟩ := g.trace
  refine ⟨z,a,run,g,pending,w,x,b,c,earlier,last,left.move ?_,last.update.record⟩
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> exact g.preserved.keep _ (by decide) (by decide) (by decide)

#print axioms layout129
#print axioms run129
#print axioms ready64
end Alias29.U2752.HT3.Launch.Group
