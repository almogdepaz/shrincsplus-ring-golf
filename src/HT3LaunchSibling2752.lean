import HT3Launch2752
import TopSeekPartner
import TopTwins

/-! Exact lazy-mode cost for empty twin lists and the STEP-one match
for a first pair of records at arbitrary aligned list addresses. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s t v : MachineState}

open TopTwins in
theorem empty_twins {im : Image} {base : Word} (layout : Layout s 0)
    (block : CodeAt im base TopTwins.code) (pc : s.pc = base) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps im s 4 4 t ∧ Exit s t 0 base := by
  have eq : s.getReg .x16 = s.getReg .x8 := BitVec.eq_of_toNat_eq (by simpa using layout.entries)
  have run := testSteps block pc
  rw [if_pos eq] at run
  let u := test.res.st.toState s (base+44)
  have regs : RegsPreserved [.x16,.x19,.x26] s u := SymState.regsPreserved rfl s _
  have frame : Frame u := by
    constructor <;> rw [regs .x4 (by decide)]
    exacts [layout.frame.aligned,layout.frame.room]
  obtain ⟨t,steps,out⟩ := frame.finish block rfl
  rw [regs .x7 (by decide),mode] at steps
  have same (p : Word) : u.getMem p = s.getMem p := rfl
  have stored : t.getMem (s.getReg .x4) = endWord s := by
    rw [out.mem,regs .x4 (by decide),if_pos rfl,endWord,endWord,
      regs .x4 (by decide),regs .x8 (by decide),same]
  refine ⟨t,run.trans steps,out.pc.trans (by rw [regs .x7 (by decide)]),
    regs.trans out.regs (by simp) (by simp),?_,?_,?_,
    u,.inl ⟨fun _ h => by omega,rfl,same⟩,out.regs _ (by decide),?_⟩
  · rw [out.cursor,regs .x7 (by decide),regs .x8 (by decide)]
  · rw [stored,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := layout.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [stored,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro p ne
    rw [out.mem,regs .x4 (by decide),if_neg ne]

/-- The post-resume inputs for the first right draw. -/
structure FirstRight (m : Mode) (v : MachineState) (par l r : Word) : Prop where
  pc : v.pc = loc (seek m) 24
  frame : v.getReg .x4 = par
  mode : v.getReg .x7 = 0
  step : v.getReg .x13 = 1
  side : v.getReg .x14 = 1
  cursor : v.getReg .x16 = l
  start : word v (v.getReg .x9) 0 = r
  sibling : word v (v.getReg .x8) 0 = l
  equal : label v r = label v l
  drawn : Span (v.getReg .x9) 64
  other : Span (v.getReg .x8) 64
  node : Span par 64
  left : Span l 32
  right : Span r 32

structure SiblingPair (m : Mode) (v w : MachineState) (par l r : Word) : Prop where
  pc : w.pc = loc (seek m) 99
  frame : w.getReg .x4 = par
  mode : w.getReg .x7 = 0
  left : w.getReg .x17 = l
  right : w.getReg .x18 = r
  step : word w par 24 = word v par 24
  cursor : word w par 28 = l + 32
  keep : ∀ p, p ≠ par + 24 → w.getMem p = v.getMem p
  regs : RegsPreserved scratch v w

theorem FirstRight.pair {par l r : Word} (d : FirstRight m v par l r) :
    ∃ w, Steps m.image v 19 19 w ∧ SiblingPair m v w par l r := by
  have c : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨x,row,atScan,b⟩ := TopSeek.range c d.pc d.other d.drawn
  have lazy : batch v = false := by rw [batch,d.mode]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have offset : displacement v = 0#64 := by rw [displacement,d.step]; rfl
  have pos : x.getReg .x20 = r := by
    rw [b.drawPtr,current,startAt,first_eq,d.start,offset,BitVec.add_zero]
  have stop : x.getReg .x22 = l + 32 := by
    rw [b.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,d.sibling,offset,BitVec.add_zero,d.side]
    rfl
  obtain ⟨y,read,here,keep,yp,_,side,cursor,draw,key,last⟩ :=
    scan c atScan (by rw [pos]; exact d.right)
  have frame := yp.trans (b.frame.trans d.frame)
  have p : slot y 0 = l := by
    rw [slot,cursor,b.cursor,d.cursor]
    exact BitVec.add_zero _
  have lim : MEMORY_BYTES < 2^32 := by decide
  have room := d.left.2
  have sum : (l+32).toNat = l.toNat + 32 := by
    have n : (32 : Word).toNat = 32 := rfl
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have more : Present y 0 := by
    rw [Present,p,last,stop]
    refine ⟨?_,d.left⟩
    rw [BitVec.ult,decide_eq_true_eq,sum]; omega
  have same : y.getReg .x21 = label y (slot y 0) := by
    rw [key,pos,p,label,label,word,word,MachineState.getMem,MachineState.getMem,keep.mem,b.mem]
    exact d.equal
  obtain ⟨w,test,dest,write,left,right⟩ := found c here
    (by rw [frame]; exact d.node) (n := 0) (fun i hi => by omega) more same
  rw [side,b.side,d.side,p,draw,pos] at left right
  have saved := write.stored
  rw [stateAddr,frame,p] at saved
  refine ⟨w,(row.trans read).trans test,dest,write.frame.trans frame,?_,left,right,?_,?_,?_,
    (b.toKept.trans keep).regs.trans write.regs (fun _ h => h) (fun _ h => h)⟩
  · exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((b.regs _ (by decide)).trans d.mode))
  · change (extractWord32 (w.getMem (par+24)) 0).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_other _ _).2,MachineState.getMem,keep.mem,b.mem]
    rfl
  · change (extractWord32 (w.getMem (par+24)) 1).zeroExtend 64 = _
    rw [saved,(WordMem.extractWord32_replaceWord32_same _ _).2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,sum]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  · intro q hq
    rw [write.keep q (by rw [stateAddr,frame]; exact hq),MachineState.getMem,keep.mem,b.mem]
    rfl

#print axioms empty_twins
#print axioms FirstRight.pair
end Alias29.U2752.HT3.Launch
