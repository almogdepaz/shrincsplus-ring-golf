import HT3LaunchLiveHeap2752

/-! Join the first records of frames 256 and 257. Their labels are
both zero. Frame 64 supplies modulus 16 for the new parent record. -/
namespace Alias29.U2752.HT3.Launch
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

variable {m : Mode} {h : Hash} {s t u v w x : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

theorem LiveHeap.table128 (live : LiveHeap s u changes128) (r : Loaded m h seed ra sp s) :
    EmptyParent u (addr 128) (addr 64) 0x3c3030 16 ∧ u.getMem (addr 128 + 32) = 0x10003200 := by
  obtain ⟨ref,_,_,ports,x,y,heap,mem⟩ := live.installed r (by unfold changes128; decide)
  have data := heap.readback 128 (by decide) (by decide)
  have get (off : Nat) := live_word mem 128 off (by decide)
  have start : ((Frames.lists 128).truncate 32).zeroExtend 64 = 0x3c3030 := by decide +kernel
  refine ⟨⟨ports,by rw [ref]; decide,?_,?_,?_,?_,by unfold Fits; decide,?_,?_,?_,
    by decide,by decide,by decide⟩,?_⟩
  · exact (get 0 (by unfold untouched changes128; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.start).trans start)
  · exact (get 4 (by unfold untouched changes128; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.finish).trans start)
  · exact (get 20 (by unfold untouched changes128; decide)).trans
      (congrArg (BitVec.zeroExtend 64) data.parent)
  · exact (live_word mem 64 12 (by decide) (by unfold untouched changes128; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).modulus)
  · constructor <;> decide
  · constructor <;> decide
  · constructor <;> decide
  · rw [mem _ (by unfold untouched changes128; decide)]
    exact data.header

/-- Both payloads use the two actual reduced reply limbs. -/
def joinWords (header tree : Word) (left right : BitVec 256) : Nat → Word
  | 0 => header
  | 1 => tree
  | 2 => left.extractLsb' 0 64
  | 3 => TopHash.high left
  | 4 => right.extractLsb' 0 64
  | 5 => TopHash.high right
  | _ => 0

private theorem packet128 {left right : BitVec 256}
    (a : JoinedRecord u 0x48f450 0x4bbb50 0x4bbcb8 left 1)
    (b : JoinedRecord u 0x48f7f8 0x4bbe20 0x4bbf88 right 1)
    (pair : SiblingPair m u w (addr 128) 0x48f450 0x48f7f8)
    (header : u.getMem (addr 128+32) = 0x10003200) (tree : u.getMem 0x2008 = s.getMem 0x2008) :
    TopHash.pairWords w = joinWords 0x10003200 (s.getMem 0x2008) left right := by
  funext i
  match i with
  | 0 => rw [TopHash.pairWords,TopHash.header,pair.frame,pair.keep _ (by decide)]; exact header
  | 1 => exact (pair.keep _ (by decide)).trans tree
  | 2 => rw [TopHash.pairWords,pair.left,pair.keep _ (by decide)]; exact a.lo
  | 3 => rw [TopHash.pairWords,pair.left,pair.keep _ (by decide)]; exact a.hi
  | 4 => rw [TopHash.pairWords,pair.right,pair.keep _ (by decide)]; exact b.lo
  | 5 => rw [TopHash.pairWords,pair.right,pair.keep _ (by decide)]; exact b.hi
  | _+6 => rfl

def changes64 := addr 128 :: (addr 128+24) :: changes128

structure Insert128 (m : Mode) (h : Hash) (s t u w x : MachineState) : Prop where
  join : LazyJoin m h u w x (addr 128) (addr 64) 0x3c3030 0x48f450 0x48f7f8 16
  words : ∃ y i, Runs m h s y (105+i) (252+i) 1 ∧ i ≤ 14 ∧ FirstPair m s y ∧
    TopHash.pairWords w =
    joinWords 0x10003200 (s.getMem 0x2008) (parentAnswer h y) (parentAnswer h t)
  live : LiveHeap s x changes64
  marks : ∀ q, Retained.Bank q → x.getMem q = u.getMem q

theorem SecondInsertion.insert128 (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) :
    ∃ w x, Runs m h u x 72 219 1 ∧ Insert128 m h s t u w x := by
  have live := b.live a
  obtain ⟨table,header⟩ := live.table128 r
  obtain ⟨w,x,run,j⟩ := (b.returning a).insert table (by constructor <;> decide)
    (by constructor <;> decide) h
  refine ⟨w,x,run,j,?_,live.join j (by decide),?_⟩
  · obtain ⟨y,i,path,le,pair,left⟩ := (b.pending a).record
    have right := (read_empty b.inserted b.table.slot b.pair.left b.pair.right
      b.table.ready.nodeFrame.lo).record
    exact ⟨y,i,path,le,pair,packet128 left right j.pair header live.tree⟩
  · intro q bank
    have lo := bank.1
    refine j.keep q ?_ ?_ (.inr (by omega)) (.inr ?_)
    · rintro rfl; exact absurd lo (by decide)
    · rintro rfl; exact absurd lo (by decide)
    · exact le_trans (by decide) lo

#print axioms LiveHeap.table128
#print axioms SecondInsertion.insert128
end Alias29.U2752.HT3.Launch
