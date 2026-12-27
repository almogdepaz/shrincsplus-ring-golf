import HT3LaunchPartner2752

/-! STEP one presents one partner. Compare both actual stored labels
and save the advanced cursor before entering the matched-pair code. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s v : MachineState}

structure FirstPair (m : Mode) (s w : MachineState) : Prop where
  pc : w.pc = loc (seek m) 99
  frame : w.getReg .x4 = addr 256
  mode : w.getReg .x7 = 0
  left : w.getReg .x17 = 0x4bbb50
  right : w.getReg .x18 = 0x4bbcb8
  cursor : word w (addr 256) 28 = 0x4bbb70
  keep : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → w.getMem p = s.getMem p

theorem RightDraw.pair_full (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w ∧ PairKept v w := by
  have c : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨x,row,atScan,r⟩ := TopSeek.range c pc
    (by rw [d.other]; unfold Span; decide) (by rw [d.drawn]; unfold Span; decide)
  have lazy : batch v = false := by rw [batch,d.mode]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have ptr := r.drawPtr
  rw [current,startAt,first_eq,d.drawn,d.start,displacement,d.step] at ptr
  have pos : x.getReg .x20 = 0x4bbcb8 := ptr
  have stop : x.getReg .x22 = 0x4bbb70 := by
    rw [r.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,d.other,d.sibling,start,displacement,d.step,d.side]
    rfl
  obtain ⟨y,read,here,keep,yp,_,side,cursor,draw,key,last⟩ :=
    scan c atScan (by rw [pos]; unfold Span; decide)
  have frame := yp.trans (r.frame.trans d.frame)
  have p : slot y 0 = 0x4bbb50 := by
    rw [slot,cursor,r.cursor,d.cursor,start]
    rfl
  have more : Present y 0 := by
    rw [Present,p,last,stop]; unfold Span; decide
  have same : y.getReg .x21 = label y (slot y 0) := by
    rw [key,pos,p]
    have a : label x 0x4bbcb8 = 0 := by
      rw [label,word,MachineState.getMem,r.mem]
      exact d.right
    rw [a,label,word,MachineState.getMem,keep.mem,r.mem]
    exact d.left.symm
  obtain ⟨w,test,dest,write,left,right⟩ := found c here
    (by rw [frame]; unfold Span; decide) (n := 0) (fun i hi => by omega) more same
  rw [side,r.side,d.side,p,draw,pos] at left right
  refine ⟨w,(row.trans read).trans test,⟨dest,write.frame.trans frame,?_,left,right,?_,?_⟩,?_,?_⟩
  · exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans
      ((r.regs _ (by decide)).trans d.mode))
  · have saved := write.stored
    rw [stateAddr,frame,p] at saved
    change (extractWord32 (w.getMem (addr 256 + 24)) 1).zeroExtend 64 = 0x4bbb70
    rw [saved,(WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl
  · intro q hq
    rw [write.keep q (by rw [stateAddr,frame]; rintro rfl; exact absurd hq (by decide)),
      MachineState.getMem,keep.mem,r.mem]
    exact d.keep q hq

  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (write.regs _ (by decide)).trans ((keep.regs _ (by decide)).trans (r.regs _ (by decide)))
  · intro q lo hi
    rw [write.keep q (by rw [stateAddr,frame]; rintro rfl; exact absurd hi (by decide)),
      MachineState.getMem,keep.mem,r.mem]
    rfl

theorem RightDraw.pair (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w := by
  obtain ⟨w,test,out,_⟩ := d.pair_full pc start
  exact ⟨w,test,out⟩

theorem Loaded.first_partner (r : Loaded m h seed ra sp s)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w := by
  obtain ⟨v,k,path,le,pc,d⟩ := r.right_draw
  obtain ⟨w,test,out⟩ := d.pair pc start
  exact ⟨w,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps test))
    (by omega) (by omega) rfl,le,out⟩

#print axioms RightDraw.pair
#print axioms Loaded.first_partner
end Alias29.U2752.HT3.Launch
