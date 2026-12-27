import HT3LaunchSecondPair2752

/-! Read the empty table in frame 257 and reconstruct its HASH input
from the two child replies and the original tree word. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure SecondTable (w : MachineState) : Prop where
  ready : TopHash.PairReady w
  table : Matched.Table w 0 1
  parent : TopHash.parent w = addr 128
  start : TopHash.start w = 0x48f7f8
  slot : TopHash.slot w = 0x48f7f8
  header : TopHash.header w = 0x13200

theorem SecondPair.table (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) : SecondTable t := by
  obtain ⟨ref,_,_,ports,x,y,heap,keep⟩ := a.installed r
  have mem (p : Word) (safe : installedWord p ∧ p ≠ addr 514 ∧ fourthSafe p) :
      t.getMem p = y.getMem p :=
    (b.keep p safe.2.2).trans (keep p safe.1 safe.2.1 safe.2.2.2.2.2)
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : installedWord (addr i + alignToDword (BitVec.ofNat 64 off)) ∧
        addr i + alignToDword (BitVec.ofNat 64 off) ≠ addr 514 ∧
        fourthSafe (addr i + alignToDword (BitVec.ofNat 64 off))) :
      word t (addr i) off = (y.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,mem _ safe]
  have get (off : Nat) := rd 257 off (by decide)
  have input : TopHash.Ports t := ⟨(b.regs _ (by decide)).trans ports.mode,
    (b.regs _ (by decide)).trans ports.src,(b.regs _ (by decide)).trans ports.bytes,
    (b.regs _ (by decide)).trans ports.dst,(b.regs _ (by decide)).trans ports.radix⟩
  have node : TopHash.Span (t.getReg .x4) 64 := by rw [b.frame]; constructor <;> decide
  have ready : TopHash.PairReady t := by
    refine ⟨input,?_,node,?_,?_⟩
    · rw [b.frame,b.regs .x6 (by decide),ref]; decide
    · rw [b.left]; constructor <;> decide
    · rw [b.right]; constructor <;> decide
  have data := heap.readback 257 (by decide) (by decide)
  have list : ((Frames.lists 257).truncate 32).zeroExtend 64 = 0x48f7f8 := by decide +kernel
  have start : TopHash.start t = 0x48f7f8 := by
    rw [TopHash.start,b.frame]
    exact (get 0 (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.start).trans list)
  have slot : TopHash.slot t = 0x48f7f8 := by
    rw [TopHash.slot,b.frame]
    exact (get 4 (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.finish).trans list)
  have parent : TopHash.parent t = addr 128 := by
    rw [TopHash.parent,b.frame]
    exact (get 20 (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) data.parent)
  refine ⟨ready,⟨⟨node,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩,parent,start,slot,?_⟩
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [b.frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [b.frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; rfl
  · rw [TopHash.modulus,parent]
    exact (rd 128 12 (by decide) (by unfold installedWord thirdSafe fourthSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus)
  · rw [TopHash.header,b.frame,mem _ (by unfold installedWord thirdSafe fourthSafe; decide)]
    exact data.header

def tipValue (a : BitVec 256) : Nat :=
  a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120

private theorem limbs {l r : Word} {a : BitVec 256} (val : l.toNat + 2^64 * r.toNat = tipValue a) :
    l = BitVec.ofNat 64 (tipValue a) ∧ r = BitVec.ofNat 64 (tipValue a / 2^64) := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat,← val]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l.isLt]
  · rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt l.isLt,Nat.zero_add,
      Nat.mod_eq_of_lt r.isLt]

def pairPayload (tree lo₁ hi₁ lo₂ hi₂ : Word) : Nat → Word
  | 0 => 0x13200
  | 1 => tree
  | 2 => lo₁
  | 3 => hi₁
  | 4 => lo₂
  | 5 => hi₂
  | _ => 0

private theorem pair_payload (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (tab : SecondTable t) :
    TopHash.pairWords t = pairPayload (s.getMem 0x2008) (t.getMem 0x4bbe20) (t.getMem 0x4bbe28)
      (t.getMem 0x4bbf88) (t.getMem (0x4bbf88 + 8)) := by
  funext i
  match i with
  | 0 => exact tab.header
  | 1 => exact b.tree.trans a.tree
  | 2 | 3 => rw [TopHash.pairWords,b.left]; rfl
  | 4 | 5 => rw [TopHash.pairWords,b.right]; rfl
  | _+6 => rfl

def secondWords (h : Hash) (s : MachineState) :=
  let l := tipValue (thirdAnswer h s)
  let r := tipValue (fourthAnswer h s)
  pairPayload (s.getMem 0x2008) (BitVec.ofNat 64 l) (BitVec.ofNat 64 (l / 2^64))
    (BitVec.ofNat 64 r) (BitVec.ofNat 64 (r / 2^64))

theorem SecondPair.words (b : SecondPair m h s v t) (a : FourthSeek m h s v k)
    (tab : SecondTable t) : TopHash.pairWords t = secondWords h s := by
  have l := limbs (a := thirdAnswer h s) b.third.value
  have r := limbs (a := fourthAnswer h s) b.fourth.value
  rw [pair_payload b a tab,l.1,l.2,r.1,r.2]
  rfl

#print axioms SecondPair.table
#print axioms SecondPair.words
end Alias29.U2752.HT3.Launch
