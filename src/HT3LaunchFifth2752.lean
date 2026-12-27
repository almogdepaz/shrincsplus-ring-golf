import HT3LaunchInsert1282752
import HT3LaunchLiveDescent2752

/-! Resume from frame 128 at STEP zero. Follow frame 64's right
branch and the left branches of 129 and 258 to the fifth tip. -/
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

variable {m : Mode} {h : Hash} {s t u v w x : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

def changes516 := (addr 64 + 24) :: changes64

theorem Insert128.ascend (a : Insert128 m h s t u w x) (r : Loaded m h seed ra sp s) :
    ∃ y, Steps m.image x 21 21 y ∧ AfterZero (addr 64) x y ∧ Seeking m s y changes516 64 := by
  have c : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨_,_,_,_,z,v,heap,mem⟩ := a.live.installed r (by unfold changes64 changes128; decide)
  have step : word x (addr 64) 24 = 0 := by
    exact (live_word mem 64 24 (by decide) (by unfold untouched changes64 changes128; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).step)
  have j := a.join
  have start : word x (x.getReg .x4) 0 = 0x3c3030 := by
    rw [← first_eq]; exact j.update.start
  obtain ⟨y,run,pc,back⟩ := c.zero_draw j.pc j.mode j.parent step
    (by rw [j.frame]; unfold Span; decide) (by unfold Span; decide)
    (by rw [j.frame]; unfold Span; decide) (by rw [start]; unfold Span; decide)
  exact ⟨y,run,back,pc,back.frame,back.mode,by unfold changes516 changes64 changes128; decide,
    a.live.zero back (by constructor <;> decide)⟩

structure FifthSeek (m : Mode) (h : Hash) (s t u z : MachineState) : Prop
    extends Seeking m s z changes516 516 where
  step64 : word z (addr 64) 24 = 1
  cursor64 : word z (addr 64) 28 = 0
  step128 : word z (addr 128) 24 = 1
  cursor128 : word z (addr 128) 28 = 0x48f470
  start : word z (addr 128) 0 = 0x3c3030
  finish : (extractWord32 (z.getMem (addr 128)) 1).toNat = 0x3c3050
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q
  trace : ∃ w x y a b, Runs m h u x 72 219 1 ∧ Insert128 m h s t u w x ∧
    Steps m.image x 21 21 y ∧ AfterZero (addr 64) x y ∧ Seeking m s y changes516 64 ∧
    Steps m.image y 18 18 a ∧ Seeking m s a changes516 129 ∧
    Steps m.image a 18 18 b ∧ Seeking m s b changes516 258 ∧
    Steps m.image b 18 18 z ∧ Kept y z ∧
    JoinedRecord z 0x3c3030 0x48f450 0x48f7f8 (parentAnswer h w) 16

theorem SecondInsertion.fifth (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) :
    ∃ z, Runs m h u z 147 294 1 ∧ FifthSeek m h s t u z := by
  obtain ⟨w,x,insert,j⟩ := b.insert128 a r
  obtain ⟨y,up,back,at64⟩ := j.ascend r
  obtain ⟨i,first,at129,ki⟩ := at64.down r
    (by unfold openRow untouched changes516 changes64 changes128; decide +kernel)
    (side := 1) (by decide) back.step back.cursor
  obtain ⟨n,second,at258,kn⟩ := at129.left r
    (by unfold openRow untouched changes516 changes64 changes128; decide +kernel)
    (by unfold untouched changes516 changes64 changes128; decide)
  obtain ⟨z,last,seek,kz⟩ := at258.left r
    (by unfold openRow untouched changes516 changes64 changes128; decide +kernel)
    (by unfold untouched changes516 changes64 changes128; decide)
  have kept := (ki.trans kn).trans kz
  have same (q : Word) : z.getMem q = y.getMem q := congrFun kept.mem q
  have read (q : Word) (ne : q ≠ addr 64 + 24) : z.getMem q = x.getMem q :=
    (same q).trans (back.keep q ne)
  have path := ((up.trans first).trans second).trans last
  refine ⟨z,LeafAll.join insert (LeafAll.steps path),seek,?_,?_,?_,?_,?_,?_,?_,
    w,x,y,i,n,insert,j,up,back,at64,first,at129,second,at258,last,kept,j.join.update.record.move ?_⟩
  · rw [word,same]; exact back.step
  · rw [word,same]; exact back.cursor
  · rw [word,read _ (by decide)]; exact j.join.step
  · rw [word,read _ (by decide)]; exact j.join.cursor
  · have start := j.join.update.start
    rw [TopHash.start,j.join.frame] at start
    rw [word,read _ (by decide)]; exact start
  · have finish := j.join.update.finish
    rw [TopHash.slot,j.join.frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at finish
    rw [read _ (by decide)]; exact finish
  · intro q bank
    exact (read q (by rintro rfl; exact absurd bank.1 (by decide))).trans (j.marks q bank)
  · intro q hq
    exact read q (by rintro rfl; exact absurd hq (by decide))

#print axioms Insert128.ascend
#print axioms SecondInsertion.fifth
end Alias29.U2752.HT3.Launch
