import HT3ResumeScan2752

/-! Batch draw bounds for each row. The machine first checks the
drawn entry against COMPLETE and clips the partners on the other side. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

theorem Row.safe (r : Row l s) (a : Arrays l s) (mode : TopSeek.batch s = true)
    (valid : TopSeek.long s = false) :
    TopHash.Span (TopSeek.current s) 32 ∧ Edge (TopSeek.clipped s).toNat := by
  obtain ⟨start,stop⟩ := Child.words a _ r.draw
  obtain ⟨other,limit⟩ := Child.words a _ r.other
  unfold Edge at start stop other limit
  have lt := r.bound
  have dist : (TopSeek.displacement s).toNat = step l s/2*32 := by
    rw [TopSeek.displacement,r.index,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have side : (s.getReg .x14 <<< (5 : Nat)).toNat = 0 ∨
      (s.getReg .x14 <<< (5 : Nat)).toNat = 32 := by
    rcases r.side with h|h <;> rw [h] <;> decide
  have here : (TopSeek.current s).toNat = (TopSeek.startAt s .x9).toNat + step l s/2*32 := by
    rw [TopSeek.current,BitVec.toNat_add_of_lt (by omega),dist]
  have endEq : (TopSeek.limit s).toNat =
      (TopSeek.startAt s .x8).toNat + step l s/2*32 + (s.getReg .x14 <<< (5 : Nat)).toNat := by
    have first : (TopSeek.startAt s .x8 + TopSeek.displacement s).toNat =
        (TopSeek.startAt s .x8).toNat + step l s/2*32 := by
      rw [BitVec.toNat_add_of_lt (by omega),dist]
    rw [TopSeek.limit,BitVec.toNat_add_of_lt (by omega),first]
  have okLong := valid
  rw [TopSeek.long,BitVec.ult,Bool.not_eq_false',decide_eq_true_eq] at valid
  constructor
  · constructor <;> try unfold MEMORY_BYTES
    all_goals omega
  · rw [TopSeek.clipped,mode,okLong]
    by_cases inside : TopSeek.within s = true
    · simp only [inside,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_eq_true,if_false]
      rw [TopSeek.within,BitVec.ult,decide_eq_true_eq] at inside
      unfold Edge; omega
    · rw [if_pos (by simp [Bool.eq_false_iff.mpr inside])]; exact limit

theorem row (code : Matched.Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 24)
    (v : Active l s ra n) (r : Row l s) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2097172 ∧ Change b l ra n s t := by
  obtain ⟨u,x,here,e⟩ := TopSeek.range code.scan pc r.other.span r.draw.span
  have bound : TopSeek.rowCost s ≤ 14 := by unfold TopSeek.rowCost; split_ifs <;> decide
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,v.mode]; decide
  have f := v.move e.toKept e.frame
  have ne : step l u = step l s := read_congr e.mem _
  have idx := e.step.trans (r.index.trans (congrArg w ne.symm))
  have lt : step l u < 2984 := ne.symm ▸ r.bound
  rw [TopSeek.rowPC,mode,Bool.true_and] at here
  by_cases big : TopSeek.long s = true
  · rw [if_pos big] at here
    obtain ⟨t,y,pc',out,_⟩ := TopSeek.advance code.scan here f.span
    exact ⟨_,_,x.trans y,by omega,(advanced f idx lt pc' out).pre e.toKept e.frame⟩
  rw [if_neg big] at here
  obtain ⟨draw,stop⟩ := r.safe v.data.toArrays mode (Bool.eq_false_iff.mpr big)
  obtain ⟨q,y,atScan,kp,fr,ix,_,ptr,dr,_,endEq⟩ := TopSeek.scan code.scan here
    (by rw [e.drawPtr]; exact ⟨draw.align,draw.hi⟩)
  have eq : step l q = step l s := read_congr (kp.mem.trans e.mem) _
  have span : TopHash.Span (q.getReg .x20) 16 := by
    rw [dr,e.drawPtr]
    have := draw.hi
    exact ⟨draw.lo,by omega,draw.align⟩
  obtain ⟨t,k,st,le,post⟩ := partners code atScan (f.move kp fr)
    (ix.trans (e.step.trans (r.index.trans (congrArg w eq.symm)))) (eq.symm ▸ r.bound)
    span (by rw [ptr,e.cursor]; exact r.ptr) (by rw [endEq,e.stop]; exact stop)
  exact ⟨_,_,(x.trans y).trans st,by omega,post.pre (e.toKept.trans kp) (fr.trans e.frame)⟩

#print axioms Row.safe
#print axioms row
end Alias29.U2752.HT3.Resume
