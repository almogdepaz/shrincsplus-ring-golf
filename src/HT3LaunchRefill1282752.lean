import HT3LaunchReturn2562752

/-! The next left return is another STEP-two comparison. The right
record at frame 257 and the new left record have label zero, so execution
reaches the nonempty pair handler at frame 128. -/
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

variable {m : Mode} {h : Hash} {s t v u w : MachineState}
  {seed : BitVec 128} {ra sp : Word}

structure Pair128 (m : Mode) (s u w : MachineState) : Prop where
  steps : Steps m.image u 25 25 w
  compared : LeftCompared m u w 128 0x48f470 0x48f7f8
  pc : w.pc = loc (seek m) 99
  left : w.getReg .x17 = 0x48f470
  right : w.getReg .x18 = 0x48f7f8
  step : word w (addr 128) 24 = 2
  cursor : word w (addr 128) 28 = 0x48f818
  start : TopHash.start w = 0x3c3030
  slot : TopHash.slot w = 0x3c3050
  parent : TopHash.parent w = addr 64
  header : TopHash.header w = 0x10003200
  ready : TopHash.PairReady w
  table : Matched.Table w 1 16
  live : LiveHeap s w refilledWrites
  marks : ∀ q, Retained.Bank q → w.getMem q = u.getMem q

theorem Return256.up (a : Return256 m h s t v u) (r : Loaded m h seed ra sp s) :
    ∃ w, Pair128 m s u w := by
  obtain ⟨w,steps,c⟩ := a.resume.compare
  have same := a.zero.trans a.waiting.zero.symm
  obtain ⟨_,pc,left,right,step,cursor⟩ := c.outcome.resolve_right (fun miss => miss.1 same)
  have live := c.live a.live (by unfold refilledWrites; decide) (by decide)
  obtain ⟨ref,_,_,ports,x,f,heap,mem⟩ := live.installed r (by unfold refilledWrites; decide)
  have frame := c.frame
  have node := heap.readback 128 (by decide) (by decide)
  have parent : TopHash.parent w = addr 64 := by
    rw [TopHash.parent,frame]
    exact (live_word mem 128 20 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.parent)
  have start : TopHash.start w = 0x3c3030 := by
    rw [TopHash.start,frame,c.keep _ (by decide)]; exact a.waiting.start
  have slot : TopHash.slot w = 0x3c3050 := by
    apply BitVec.eq_of_toNat_eq
    rw [TopHash.slot,frame,c.keep _ (by decide)]; exact a.waiting.finish
  have span : TopHash.Span (w.getReg .x4) 64 := by rw [frame]; constructor <;> decide
  refine ⟨w,steps,c,pc,left,right,step,cursor,start,slot,parent,?_,
    ⟨ports,?_,span,?_,?_⟩,⟨⟨span,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩,live,?_⟩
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
    exact (live_word mem 64 12 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).modulus)
  · intro q bank
    exact c.keep q (by rintro rfl; exact absurd bank.1 (by decide))

/-- The fresh low and high limbs stay available at the next HASH entry. -/
theorem Pair128.payload (b : Pair128 m s u w) (a : Return256 m h s t v u) :
    w.getMem 0x48f470 = (parentAnswer h t).extractLsb' 0 64 ∧
      w.getMem 0x48f478 = TopHash.high (parentAnswer h t) := by
  rw [b.compared.keep _ (by decide),b.compared.keep _ (by decide)]
  exact ⟨a.record.1,a.record.2.1⟩

#print axioms Return256.up
#print axioms Pair128.payload
end Alias29.U2752.HT3.Launch.Group
