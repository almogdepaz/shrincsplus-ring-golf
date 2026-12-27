import HT3LaunchFourth2752

/-! Read a fresh modulus-one tip at seek and enter the HASH routine.
All addresses and the header come from the installed frame for leaf three. -/
namespace Alias29.U2752.HT3.Launch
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

variable {m : Mode} {h : Hash} {s t v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

/-- The inputs needed at any fresh tip with parent modulus one. -/
structure FreshTip (m : Mode) (v : MachineState) (node par buf head dest : Word) : Prop where
  pc : v.pc = seek m
  frame : v.getReg .x4 = node
  nonroot : v.getReg .x4 ≠ v.getReg .x6
  left : field v 16 = 0
  room : (field v 4).ult (field v 8) = true
  triple : TopHash.triple v = buf
  header : TopHash.header v = head
  parent : TopHash.parent v = par
  start : TopHash.start v = dest
  slot : TopHash.slot v = dest
  modulus : TopHash.modulus v = divisor 1
  ready : TopHash.TipReady v
  space : TopHash.Space v

variable {node par buf head dest : Word}

theorem FreshTip.nonce (a : FreshTip m v node par buf head dest) : TopHash.nonce v = 0 := by
  change (TopHash.slot v - TopHash.start v) >>> (5 : Nat) = 0
  rw [a.slot,a.start,BitVec.sub_self]
  rfl

theorem FreshTip.enter (a : FreshTip m v node par buf head dest) :
    ∃ t, Steps m.image v 6 6 t ∧ t.pc = rightPC m ∧ t.getReg .x4 = node ∧
      Kept v t ∧ TopHash.TipReady t ∧ TopHash.Space t ∧
      TopHash.modulus t = divisor 1 ∧ TopHash.nonce t = 0 ∧ TopHash.tipWords t = TopHash.tipWords v := by
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have hf : root v = false := by simp [root,a.nonroot]
  have free : TopSeek.full v = false := by rw [TopSeek.full,a.room]; rfl
  have frame := a.ready.nodeFrame
  obtain ⟨t,run,pc,pos,k⟩ := TopSeek.seek code a.pc ⟨frame.align,frame.hi⟩
  simp only [seekPC,seekCost,hf,free,Bool.false_eq_true,if_false] at run pc
  rw [TopSeek.tip,a.left] at pc
  have eq (p : Word) : t.getMem p = v.getMem p := congrFun k.mem p
  have triple : TopHash.triple t = TopHash.triple v := by rw [TopHash.triple,pos,eq]; rfl
  have parent : TopHash.parent t = TopHash.parent v := by rw [TopHash.parent,pos,eq]; rfl
  have slot : TopHash.slot t = TopHash.slot v := by rw [TopHash.slot,pos,eq]; rfl
  have same : TopHash.nonce t = TopHash.nonce v := by simp only [TopHash.nonce,pos,eq]
  have ports := a.ready
  refine ⟨t,run,pc.trans (by cases m <;> rfl),pos.trans a.frame,k,
    ⟨⟨(k.regs _ (by decide)).trans ports.mode,(k.regs _ (by decide)).trans ports.src,
      (k.regs _ (by decide)).trans ports.bytes,(k.regs _ (by decide)).trans ports.dst,
      (k.regs _ (by decide)).trans ports.radix⟩,pos.symm ▸ frame,triple.symm ▸ ports.nodes⟩,
    ?_,?_,same.trans a.nonce,?_⟩
  · refine ⟨pos.symm ▸ frame,parent.symm ▸ a.space.parentFrame,slot.symm ▸ a.space.dest,?_,?_⟩
    · rw [pos,slot]; exact a.space.nodeBefore
    · rw [parent,slot]; exact a.space.parentBefore
  · rw [TopHash.modulus,parent,eq]; exact a.modulus
  · funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
      simp only [TopHash.tipWords,TopHash.tipHeader,TopHash.header,same,pos,triple,eq]

theorem FourthSeek.fresh (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    FreshTip m v (addr 515) (addr 257) 0x800d8 0x33100 0x4bbf88 := by
  obtain ⟨ref,_,_,ports,x,y,heap,keep⟩ := a.installed r
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : installedWord (addr i + alignToDword (BitVec.ofNat 64 off)) ∧
        addr i + alignToDword (BitVec.ofNat 64 off) ≠ addr 514 ∧
        addr i + alignToDword (BitVec.ofNat 64 off) ≠ addr 257 + 24) :
      word v (addr i) off = (y.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ safe.1 safe.2.1 safe.2.2]
  have leaf := heap.readback 515 (by decide) (by decide)
  have par := heap.readback 257 (by decide) (by decide)
  have get (i : Nat) := rd 515 i (by decide)
  have list : ((Frames.lists 515).truncate 32).zeroExtend 64 = 0x4bbf88 := by decide +kernel
  have triple : TopHash.triple v = 0x800d8 := by
    rw [TopHash.triple,a.frame]
    exact (get 40 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (leaf.triple (by decide)))
  have parent : TopHash.parent v = addr 257 := by
    rw [TopHash.parent,a.frame]
    exact (get 20 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.parent)
  have slot : TopHash.slot v = 0x4bbf88 := by
    rw [TopHash.slot,a.frame]
    exact (get 4 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.finish).trans list)
  have span : TopHash.Span (v.getReg .x4) 64 := by rw [a.frame]; constructor <;> decide
  refine ⟨a.pc,a.frame,by rw [a.frame,ref]; decide,?_,?_,triple,?_,parent,?_,slot,?_,
      ⟨ports,span,?_⟩,⟨span,?_,?_,?_,?_⟩⟩
  · rw [field,a.frame]
    exact (get 16 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.left)
  · rw [field,field,a.frame,get 4 (by unfold installedWord thirdSafe; decide),
      get 8 (by unfold installedWord thirdSafe; decide)]
    rw (config := { transparency := .default }) [leaf.finish,leaf.limit]
    decide +kernel
  · rw [TopHash.header,a.frame,keep _ (by unfold installedWord thirdSafe; decide) (by decide) (by decide)]
    exact leaf.header
  · rw [TopHash.start,a.frame]
    exact (get 0 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.start).trans list)
  · rw [TopHash.modulus,parent]
    exact (rd 257 12 (by decide) (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.modulus)
  · rw [triple]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [a.frame,slot]; decide
  · rw [parent,slot]; decide

#print axioms FreshTip.nonce
#print axioms FreshTip.enter
#print axioms FourthSeek.fresh
end Alias29.U2752.HT3.Launch
