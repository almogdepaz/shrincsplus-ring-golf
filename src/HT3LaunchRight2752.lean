import HT3Launch2752

/-! The first parent has STEP one and no cursor. Its next fresh draw
descends to heap index 513, the tip for the second leaf. -/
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

variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t : MachineState}

private def visible (p : Word) :=
  (0x96000 ≤ p.toNat ∧ p.toNat < 0x96018) ∨
  (0x9a040 ≤ p.toNat ∧ p.toNat < 0x9a080)

private def room (s : MachineState) (j : Nat) :=
  (word s (addr j) 4).ult (word s (addr j) 8) = true

private structure Layout (s : MachineState) : Prop where
  frame : s.getReg .x4 = addr 256
  ref : s.getReg .x6 = 0x92040
  mode : s.getReg .x7 = 0
  ports : TopHash.Ports s
  step : word s (addr 256) 24 = 1
  cursor : word s (addr 256) 28 = 0
  left : word s (addr 256) 16 = addr 512
  space : room s 256
  child : room s 513
  tip : word s (addr 513) 16 = 0
  triple : word s (addr 513) 40 = 0x80048
  par : word s (addr 513) 20 = addr 256
  start : word s (addr 513) 0 = 0x4bbcb8
  stop : word s (addr 513) 4 = 0x4bbcb8
  header : s.getMem (addr 513 + 32) = 0x13100
  modulus : word s (addr 256) 12 = divisor 1

private theorem layout (q : Loaded m h seed ra sp s) : Layout s := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,parent⟩ := q.trace
  obtain ⟨a,v,heap,mem⟩ := record.snapshot.init
  have keep (p : Word) (safe : visible p) : s.getMem p = v.getMem p := by
    refine (parent.keep p ?_ ?_).trans (mem p ?_ ?_)
    · rintro rfl
      exact absurd safe (by unfold visible; decide)
    · rintro rfl
      exact absurd safe (by unfold visible; decide)
    · unfold visible at safe; omega
    · unfold visible at safe; omega
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : visible (addr i + alignToDword (BitVec.ofNat 64 off))) :
      word s (addr i) off = (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ safe]
  have par := heap.readback 256 (by decide) (by decide)
  have tip := heap.readback 513 (by decide) (by decide)
  have full (i : Nat) (lo : 1 ≤ i) (hi : i < 824) (al : (addr i).toNat % 8 = 0)
      (start : visible (addr i + alignToDword (BitVec.ofNat 64 4)))
      (stop : visible (addr i + alignToDword (BitVec.ofNat 64 8)))
      (fits : (((Frames.lists i).truncate 32).zeroExtend 64).ult
        (((Frames.limit i (Frames.lists i)).truncate 32).zeroExtend 64) = true) :
      room s i := by
    have x := heap.readback i lo hi
    rw [room,rd i 4 al start,rd i 8 al stop]
    change ((v.getWord32 (addr i + 4)).zeroExtend 64).ult
      ((v.getWord32 (addr i + 8)).zeroExtend 64) = true
    rw [x.finish,x.limit,fits]
  have ports := record.snapshot.ports
  refine ⟨parent.frame,(parent.retained _ (by decide)).trans record.snapshot.root,parent.mode,
    ⟨(parent.retained _ (by decide)).trans ports.mode,(parent.retained _ (by decide)).trans ports.src,
     (parent.retained _ (by decide)).trans ports.bytes,(parent.retained _ (by decide)).trans ports.dst,
     (parent.retained _ (by decide)).trans ports.radix⟩,parent.step,parent.cursor,?_,?_,?_,?_,?_,?_,
     ?_,?_,?_,?_⟩
  · exact (rd 256 16 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.left)
  · exact full 256 (by decide) (by decide) (by decide) (by unfold visible; decide)
      (by unfold visible; decide) (by decide +kernel)
  · exact full 513 (by decide) (by decide) (by decide) (by unfold visible; decide)
      (by unfold visible; decide) (by decide +kernel)
  · exact (rd 513 16 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) tip.left)
  · exact (rd 513 40 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (tip.triple (by decide)))
  · exact (rd 513 20 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) tip.parent)
  · rw [word,parent.keep _ (by decide) (by decide)]
    exact record.sibling
  · rw [word,parent.keep _ (by decide) (by decide)]
    exact record.siblingEnd
  · exact (keep _ (by unfold visible; decide)).trans tip.header
  · exact (rd 256 12 (by decide) (by unfold visible; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.modulus)


private theorem visit {im : Image} {b x : Word} {j : Nat} (code : CodeAt im b TopSeek.code)
    (pc : s.pc = b) (ptr : s.getReg .x4 = addr j) (ref : s.getReg .x6 = 0x92040)
    (nr : addr j ≠ 0x92040) (span : Span (addr j) 64)
    (ok : room s j) (left : word s (addr j) 16 = x) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc b (if x == 0 then 65 else 6) ∧
      t.getReg .x4 = addr j ∧ Kept s t := by
  have hf : root s = false := by rw [root,ptr,ref]; exact beq_eq_false_iff_ne.mpr nr
  have free : TopSeek.full s = false := by
    unfold room at ok
    rw [TopSeek.full,field,field,ptr,ok]
    rfl
  obtain ⟨t,run,here,pos,keep⟩ := TopSeek.seek code pc (ptr.symm ▸ span)
  simp only [seekPC,seekCost,hf,free,Bool.false_eq_true,if_false] at run here
  rw [tip,field,ptr,left] at here
  exact ⟨t,run,here,pos.trans ptr,keep⟩

private theorem descend {im : Image} {b : Word} (c : CodeAt im b TopSeek.code)
    (pc : s.pc = b) (q : Layout s) :
    ∃ t, Steps im s 24 24 t ∧ t.pc = loc b 65 ∧ t.getReg .x4 = addr 513 ∧ Kept s t := by
  obtain ⟨u,seek₁,here,ptr,keep⟩ := visit c pc q.frame q.ref (by decide)
    (by unfold Span; decide) q.space q.left
  have atJoin : u.pc = loc b 6 := here
  obtain ⟨v,run,next,out⟩ := TopSeek.join c atJoin (by rw [ptr]; unfold Span; decide)
  have same (i : Nat) : field u i = word s (addr 256) i := by
    rw [field,ptr,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  have empty : TopSeek.live u = false := by rw [TopSeek.live,same,q.cursor]; rfl
  have lazy : batch u = false := by rw [batch,keep.regs _ (by decide),q.mode]; rfl
  have target := out.frame
  simp only [joinCost,joinPC,empty,lazy,Bool.false_eq_true,Bool.false_or,if_false]
    at run next target
  rw [draw,same,same,q.left,q.step] at target
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  have preserved := keep.trans out.toKept
  have child : room v 513 := by
    unfold room word MachineState.getMem
    rw [preserved.mem]
    exact q.child
  have leaf : word v (addr 513) 16 = 0 := by
    rw [word,MachineState.getMem,preserved.mem]
    exact q.tip
  obtain ⟨t,seek₂,dest,tipPtr,last⟩ := visit c next (j := 513) target
    ((preserved.regs _ (by decide)).trans q.ref) (by decide)
    (by unfold Span; decide) child leaf
  exact ⟨t,(seek₁.trans run).trans seek₂,dest,tipPtr,preserved.trans last⟩

def rightPC : Mode → Word | .keygen => 0x1480 | .sign => 0x5b40

/-- Frame 513 is leaf one. The empty list makes this its nonce-zero
tip, with the list entry immediately following frame 512's allocation. -/
structure RightTip (m : Mode) (s t : MachineState) : Prop where
  pc : t.pc = rightPC m
  frame : t.getReg .x4 = addr 513
  triple : TopHash.triple t = 0x80048
  header : TopHash.header t = 0x13100
  nonce : TopHash.nonce t = 0
  parent : TopHash.parent t = addr 256
  start : TopHash.start t = 0x4bbcb8
  slot : TopHash.slot t = 0x4bbcb8
  modulus : TopHash.modulus t = divisor 1
  ready : TopHash.TipReady t
  space : TopHash.Space t
  kept : Kept s t

theorem Loaded.right_tip (r : Loaded m h seed ra sp s) :
    ∃ t, Steps m.image s 24 24 t ∧ RightTip m s t := by
  have c : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have q := layout r
  obtain ⟨t,run,pc,ptr,k⟩ := descend c r.pc q
  have same (p : Word) : t.getMem p = s.getMem p := congrFun k.mem p
  have triple : TopHash.triple t = 0x80048 := by
    rw [TopHash.triple,ptr,same]; exact q.triple
  have parent : TopHash.parent t = addr 256 := by
    rw [TopHash.parent,ptr,same]; exact q.par
  have slot : TopHash.slot t = 0x4bbcb8 := by
    rw [TopHash.slot,ptr,same]; exact q.stop
  have start : TopHash.start t = 0x4bbcb8 := by
    rw [TopHash.start,ptr,same]; exact q.start
  have node : TopHash.Span (t.getReg .x4) 64 := by rw [ptr]; constructor <;> decide
  have ready : TopHash.TipReady t := by
    refine ⟨⟨(k.regs _ (by decide)).trans q.ports.mode,(k.regs _ (by decide)).trans q.ports.src,
      (k.regs _ (by decide)).trans q.ports.bytes,(k.regs _ (by decide)).trans q.ports.dst,
      (k.regs _ (by decide)).trans q.ports.radix⟩,node,?_⟩
    rw [triple]; constructor <;> decide
  refine ⟨t,run,pc.trans (by cases m <;> rfl),ptr,triple,?_,?_,parent,start,slot,?_,ready,
    ⟨node,?_,?_,?_,?_⟩,k⟩
  · rw [TopHash.header,ptr,same,q.header]
  · change (TopHash.slot t - TopHash.start t) >>> (5 : Nat) = 0
    rw [slot,start,BitVec.sub_self]
    rfl
  · rw [TopHash.modulus,parent,same]
    exact q.modulus
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [ptr,slot]; decide
  · rw [parent,slot]; decide

#print axioms Loaded.right_tip
end Alias29.U2752.HT3.Launch
