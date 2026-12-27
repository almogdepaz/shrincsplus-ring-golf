import HT3LaunchRefillCompare2752

/-! Read the updated table at frame 256. Its first slot is still
occupied. A new pair will append at the next slot and scan one older record. -/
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

variable {m : Mode} {h : Hash} {s z y t : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure Pair256 (m : Mode) (t : MachineState) : Prop where
  pc : t.pc = loc (seek m) 99
  frame : t.getReg .x4 = addr 256
  mode : t.getReg .x7 = 0
  left : t.getReg .x17 = 0x4bbb70
  right : t.getReg .x18 = 0x4bbcb8
  step : word t (addr 256) 24 = 2
  cursor : word t (addr 256) 28 = 0x4bbcd8
  start : TopHash.start t = 0x48f450
  slot : TopHash.slot t = 0x48f470
  parent : TopHash.parent t = addr 128
  header : TopHash.header t = 0x3200
  ready : TopHash.PairReady t
  table : Matched.Table t 1 1

theorem Compared256.table (b : Compared256 m h s z y t k) (r : Loaded m h seed ra sp s)
    (same : label t 0x4bbcb8 = 0) : Pair256 m t := by
  obtain ⟨_,pc,left,right,step,cursor⟩ := b.outcome.resolve_right (fun miss => miss.1 same)
  obtain ⟨ref,_,_,ports,x,f,heap,mem⟩ := b.live.installed r (by unfold refilledWrites; decide)
  have frame := b.result.frame
  have node := heap.readback 256 (by decide) (by decide)
  have parent : TopHash.parent t = addr 128 := by
    rw [TopHash.parent,frame]
    exact (live_word mem 256 20 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.parent)
  have start : TopHash.start t = 0x48f450 := by
    rw [TopHash.start,frame]; exact b.start
  have slot : TopHash.slot t = 0x48f470 := by
    apply BitVec.eq_of_toNat_eq
    rw [TopHash.slot,frame]; exact b.finish
  have span : TopHash.Span (t.getReg .x4) 64 := by rw [frame]; constructor <;> decide
  refine ⟨pc,frame,b.result.mode,left,right,step,cursor,start,slot,parent,?_,
    ⟨ports,?_,span,?_,?_⟩,⟨⟨span,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩⟩
  · rw [TopHash.header,frame,mem _ (by unfold untouched refilledWrites; decide)]
    exact node.header
  · rw [frame,ref]; decide
  · rw [left]; constructor <;> decide
  · rw [right]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; decide
  · rw [TopHash.modulus,parent]
    exact (live_word mem 128 12 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus)

theorem Compared256.branches (b : Compared256 m h s z y t k) (r : Loaded m h seed ra sp s) :
    (label t 0x4bbcb8 = 0 ∧ Pair256 m t) ∨
    (label t 0x4bbcb8 ≠ 0 ∧ Seeking m s t refilledWrites 256 ∧ DrawRow t 256 ∧
      word t (addr 256) 24 = 3 ∧ word t (addr 256) 28 = 0) := by
  rcases b.outcome with ⟨hit,_⟩ | ⟨miss,seek,step,cursor⟩
  · exact .inl ⟨hit,b.table r hit⟩
  refine .inr ⟨miss,seek,?_,step,cursor⟩
  apply draw_row seek r (by decide) (by decide)
    (by unfold untouched refilledWrites; decide) (by unfold untouched refilledWrites; decide)
  rw [b.finish]
  decide +kernel

#print axioms Compared256.table
#print axioms Compared256.branches
end Alias29.U2752.HT3.Launch.Group
