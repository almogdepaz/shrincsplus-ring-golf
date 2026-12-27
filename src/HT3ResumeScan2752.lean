import HT3ResumeDraw2752

/-! Scan partners from the saved cursor. The scan needs doubleword
alignment, even when the cursor and clipped end differ modulo 32. -/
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

def Act (b : Word) (l : Level) (i : Nat) (t : MachineState) :=
  (t.pc = loc b 141 ∧ step l t = i+1) ∨
  (t.pc = loc b 240 ∧ step l t = i ∧ TopHash.PairReady t)

structure Change (b : Word) (l : Level) (ra : Word) (n : Nat) (s t : MachineState) : Prop where
  kept : Kept l s t
  next : Active l t ra n
  act : Act b l (step l s) t

theorem Change.pre (a : Change b l ra n t u) (e : TopSeek.Kept s t)
    (frame : t.getReg .x4 = s.getReg .x4) : Change b l ra n s u :=
  ⟨(Kept.of_seek e frame).trans a.kept,a.next,
    by rw [show step l s = step l t from (read_congr e.mem _).symm]; exact a.act⟩

private theorem written {x : Word} (v : Active l s ra n) (e : TopSeek.Write s t x) :
    Kept l s t ∧ read t (l.f+4) = l.start+32*n ∧
    step l t = (extractWord32 x 0).toNat ∧ cur l t = (extractWord32 x 1).toNat := by
  have addr : TopSeek.stateAddr s = w (l.f+24) := by
    rw [TopSeek.stateAddr,v.frame]; exact bv_ofNat_add _ _
  have keep (q : Nat) (al : q%4=0) (hi : q+4≤2^24) (ne : q ≠ l.f+24)
      (ne' : q ≠ l.f+28) : read t q = read s q := by
    have diff : alignToDword (w q) ≠ TopSeek.stateAddr s := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [addr,alignToDword_toNat,small (by omega),small (by cases l <;> decide)] at this
      omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,e.keep _ diff]
  have regs : ∀ r ∈ Before.stable, r ∉ TopSeek.scratch := by decide
  refine ⟨⟨fun r h => e.regs r (regs r h),e.frame,e.regs _ (by decide),
    e.keep _ (by rw [addr]; cases l <;> decide),?_⟩,
    (keep _ (by cases l <;> decide) (by cases l <;> decide) (by omega) (by omega)).trans v.count,?_⟩
  · rintro q ⟨_,al,hi,_,a,c,_⟩; exact keep q al hi a c
  · rw [← e.stored,addr]
    cases l <;> exact ⟨rfl,rfl⟩

theorem advanced (v : Active l s ra n) (index : s.getReg .x13 = w (step l s))
    (lt : step l s < 2984) (pc : t.pc = loc b 141) (e : TopSeek.Write s t (TopSeek.incWord s)) :
    Change b l ra n s t := by
  obtain ⟨keep,count,next,empty⟩ := written v e
  rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_same _ _).2] at empty
  rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_other _ _).2,
    (WordMem.extractWord32_replaceWord32_same _ _).1,index,
    show w (step l s) + 1 = w (step l s+1) from bv_ofNat_add _ _,
    BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,small (by omega),
    Nat.mod_eq_of_lt (by omega)] at next
  exact ⟨keep,v.update keep count v.bound (by omega) (.inl empty),.inl ⟨pc,next⟩⟩

theorem matched (v : Active l s ra n) (lt : step l s < 2984)
    (draw : TopHash.Span (s.getReg .x20) 16) (ptr : Address (s.getReg .x16).toNat)
    (fit : (s.getReg .x16).toNat + 32*i + 32 ≤ 2^24)
    (pc : t.pc = TopSeek.loc (loc b 141) 99)
    (e : TopSeek.Write s t (replaceWord32 (s.getMem (TopSeek.stateAddr s)) 1
      ((TopSeek.slot s i + 32).truncate 32)))
    (x : t.getReg .x17 = if s.getReg .x14 != 0 then TopSeek.slot s i else s.getReg .x20)
    (y : t.getReg .x18 = if s.getReg .x14 != 0 then s.getReg .x20 else TopSeek.slot s i) :
    Change b l ra n s t := by
  obtain ⟨keep,count,next,pos⟩ := written v e
  rw [(WordMem.extractWord32_replaceWord32_other _ _).2,TopSeek.stateAddr,v.frame] at next
  have eq : step l t = step l s := by cases l <;> exact next
  have slot : (TopSeek.slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i<2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [(WordMem.extractWord32_replaceWord32_same _ _).2,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_add,slot,show (32 : Word).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega : (s.getReg .x16).toNat + 32*i + 32 < 2^64),
    Nat.mod_eq_of_lt (by omega)] at pos
  unfold Address at ptr
  have partner : TopHash.Span (TopSeek.slot s i) 16 := by
    constructor <;> rw [slot] <;> try unfold MEMORY_BYTES
    all_goals omega
  have live := v.update keep count v.bound (by omega) (.inr ⟨by omega,by unfold Address; omega⟩)
  refine ⟨keep,live,.inr ⟨?_,eq,live.control.ports,?_,?_,?_,?_⟩⟩
  · rw [pc,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  · rw [live.frame,live.control.root]; cases l <;> decide
  · rw [live.frame]; cases l <;> constructor <;> decide
  · rw [x]; split <;> assumption
  · rw [y]; split <;> assumption

theorem partners (code : Matched.Blocks im b) (pc : s.pc = TopSeek.loc (loc b 141) 39)
    (v : Active l s ra n) (index : s.getReg .x13 = w (step l s))
    (lt : step l s < 2984) (draw : TopHash.Span (s.getReg .x20) 16)
    (ptr : Address (s.getReg .x16).toNat) (stop : Edge (s.getReg .x22).toNat) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2097157 ∧ Change b l ra n s t := by
  have span := v.span
  have p := ptr
  unfold Address at ptr
  unfold Edge at stop
  let k := ((s.getReg .x22).toNat + 31 - (s.getReg .x16).toNat)/32
  have addr (i : Nat) (hi : i ≤ k) : (TopSeek.slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
    unfold k at hi
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have present (i : Nat) (hi : i < k) : TopSeek.Present s i := by
    simp only [TopSeek.Present,BitVec.ult,decide_eq_true_eq,TopSeek.Span,MEMORY_BYTES,addr i hi.le]
    unfold k at hi
    omega
  by_cases hit : ∃ i < k, s.getReg .x21 = TopSeek.label s (TopSeek.slot s i)
  · let i := Nat.find hit
    obtain ⟨hi,eq⟩ := Nat.find_spec hit
    have prev : TopSeek.Skipped s i := fun j hj =>
      ⟨present j (lt_trans hj hi),fun e => Nat.find_min hit hj ⟨lt_trans hj hi,e⟩⟩
    obtain ⟨t,run,here,e,x,y⟩ := TopSeek.found code.scan pc span prev (present i hi) eq
    unfold k at hi
    exact ⟨t,_,run,by unfold i; omega,matched (i := i) v lt draw p (by omega) here e x y⟩
  · have prev : TopSeek.Skipped s k := fun i hi => ⟨present i hi,fun e => hit ⟨i,hi,e⟩⟩
    have done : (TopSeek.slot s k).ult (s.getReg .x22) = false := by
      simp only [BitVec.ult,addr k le_rfl,decide_eq_false_iff_not]
      unfold k
      omega
    obtain ⟨t,run,here,e,_⟩ := TopSeek.exhausted_range code.scan pc span prev done
    exact ⟨t,_,run,by unfold k; omega,advanced v index lt here e⟩

#print axioms advanced
#print axioms matched
#print axioms partners
end Alias29.U2752.HT3.Resume
