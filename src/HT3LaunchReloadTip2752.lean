import HT3LaunchReload2752
import HT3LaunchOffer2752

/-! The second draw at frame 512. Recover START and END from
the first tip and the nonce-one packet from the same loaded heap. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s z y u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem Reload.tip (a : Reload m s z y) (r : Loaded m h seed ra sp s) :
    AppendTip m y 512 0x4bbb50 0x4bbb70 1 ∧
      TopHash.triple y = 0x80000 ∧ TopHash.header y = 0x3100 := by
  obtain ⟨ref,_,_,ports,x,f,heap,mem⟩ := a.live.installed r a.link
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := r.trace
  have old := a.live.keep (addr 512) (by decide) (by decide) (by unfold renewed; decide)
  have node := heap.readback 512 (by decide) (by decide)
  have get (off : Nat) := live_word mem 512 off (by decide)
  have triple : TopHash.triple y = 0x80000 := by
    rw [TopHash.triple,a.frame]
    exact (get 40 (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (node.triple (by decide)))
  have parent : TopHash.parent y = addr 256 := by
    rw [TopHash.parent,a.frame]
    exact (get 20 (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.parent)
  have slot : TopHash.slot y = 0x4bbb70 := by
    apply BitVec.eq_of_toNat_eq
    rw [TopHash.slot,a.frame,old,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
    exact par.finish
  have span : TopHash.Span (y.getReg .x4) 64 := by rw [a.frame]; constructor <;> decide
  refine ⟨⟨a.pc,a.frame,a.mode,by rw [a.frame,ref]; decide,?_,?_,parent,?_,?_,slot,by decide,
    by unfold slotOK; decide,by unfold slotOK; decide,by decide,⟨ports,span,?_⟩,⟨span,?_,?_,?_,?_⟩⟩,triple,?_⟩
  · rw [field,a.frame]
    exact (get 16 (by unfold untouched renewed; decide)).trans (congrArg (BitVec.zeroExtend 64) node.left)
  · have endEq : field y 4 = 0x4bbb70 := by
      change (extractWord32 (y.getMem (y.getReg .x4 + 0#64)) 1).zeroExtend 64 = _
      rw [BitVec.add_zero]; exact slot
    rw [endEq,field,a.frame,(get 8 (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.limit)]
    decide +kernel
  · rw [TopHash.modulus,parent]
    exact (live_word mem 256 12 (by decide) (by unfold untouched renewed; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 256 (by decide) (by decide)).modulus)
  · rw [TopHash.start,a.frame,old]; exact par.start
  · rw [triple]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [a.frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [TopHash.header,a.frame,mem _ (by unfold untouched renewed; decide)]
    exact node.header

def reloadWords (s : MachineState) : Nat → Word
  | 0 => 0x3100 ||| (1 <<< (33 : Nat)) ||| (s.getMem 0x80010 <<< (40 : Nat)) |||
      (s.getMem 0x80028 <<< (41 : Nat)) ||| (s.getMem 0x80040 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | i+2 => FirstEntry.words s (i+2)

theorem Reload.words (a : Reload m s z y) (r : Loaded m h seed ra sp s) :
    TopHash.tipWords y = reloadWords s := by
  obtain ⟨tip,triple,header⟩ := a.tip r
  have mem (q : Word) (safe : 0x80000 ≤ q.toNat ∧ q.toNat < 0xb2010 ∧ q ∉ renewed) :=
    a.live.keep q safe.1 safe.2.1 safe.2.2
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,header,tip.nonce,triple,
      mem _ (by unfold renewed; decide),mem _ (by unfold renewed; decide),mem _ (by unfold renewed; decide)]
    rfl
  | 1 => exact a.live.tree
  | 2 | 3 | 4 | 5 | 6 | 7 =>
    rw [TopHash.tipWords,triple,mem _ (by unfold renewed; decide)]
    rfl
  | _+8 => rfl

#print axioms Reload.tip
#print axioms Reload.words
end Alias29.U2752.HT3.Launch.Group
