import HT3ResumeState2752

/-! Execute seek and join in batch mode. A fresh draw checks the
completed lengths. A live cursor goes directly to the same row. -/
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

def Child (l : Level) (p : Word) := p = w l.kid ∨ p = w (l.kid+64)

structure Row (l : Level) (s : MachineState) : Prop where
  index : s.getReg .x13 = w (step l s)
  bound : step l s < 2984
  side : s.getReg .x14 = 0 ∨ s.getReg .x14 = 1
  other : Child l (s.getReg .x8)
  draw : Child l (s.getReg .x9)
  ptr : Address (s.getReg .x16).toNat

theorem Child.span {p : Word} (h : Child l p) : TopSeek.Span p 64 := by
  cases h <;> subst p <;> cases l <;> unfold TopSeek.Span <;> decide

theorem Child.words (a : Arrays l s) (r : Reg) (h : Child l (s.getReg r)) :
    Edge (TopSeek.startAt s r).toNat ∧ Edge (TopSeek.complete s r).toNat := by
  have rd (x q : Nat) (al : x%8=0) (hi : x ≤ 2^24)
      (valid : Edge (read s (x+q))) : Edge (TopSeek.word s (w x) q).toNat := by
    rw [Loop.field _ _ al hi,small (by have := valid.2.2; omega)]; exact valid
  rw [TopSeek.startAt,TopSeek.first_eq,TopSeek.complete]
  rcases h with eq|eq <;> rw [eq]
  · exact ⟨rd _ 0 (by cases l <;> decide) (by cases l <;> decide) a.first,
      rd _ 44 (by cases l <;> decide) (by cases l <;> decide) a.stop⟩
  · exact ⟨rd _ 0 (by cases l <;> decide) (by cases l <;> decide) a.second,
      rd _ 44 (by cases l <;> decide) (by cases l <;> decide) a.last⟩

private theorem order (v : Active l s ra n) (e : TopSeek.Children s t) :
    Child l (t.getReg .x8) ∧ Child l (t.getReg .x9) ∧
    (t.getReg .x14 = 0 ∨ t.getReg .x14 = 1) ∧ TopSeek.total t = total l s := by
  have bit : TopSeek.side (TopSeek.field s 24) = 0 ∨ TopSeek.side (TopSeek.field s 24) = 1 := by
    have low : (TopSeek.field s 24 &&& (1 : Word)) =
        BitVec.setWidth 64 (BitVec.ofBool ((TopSeek.field s 24).getLsbD 0)) :=
      BitVec.and_one_eq_setWidth_ofBool_getLsbD
    rw [TopSeek.side,low]
    cases (TopSeek.field s 24).getLsbD 0 <;> decide
  have kids : TopSeek.field s 16 = w l.kid := (v.word 16).trans (congrArg w v.header.kids)
  have pair : (t.getReg .x8 = w l.kid ∧ t.getReg .x9 = w (l.kid+64)) ∨
      (t.getReg .x8 = w (l.kid+64) ∧ t.getReg .x9 = w l.kid) := by
    rw [e.partner,e.drawn,TopSeek.other,TopSeek.draw,kids,TopSeek.offset]
    rcases bit with h|h <;> rw [h] <;> cases l <;> decide
  have rd (p i : Nat) (h : p = l.kid ∨ p = l.kid+64) :
      TopSeek.word t (w p) i = w (read s (p+i)) := by
    rcases h with rfl|rfl <;>
      exact (Loop.field _ _ (by cases l <;> decide) (by cases l <;> decide) _).trans
        (congrArg w (read_congr e.mem _))
  have assoc (x y z : Word) : x + y - z = x + (y-z) := by
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine ⟨?_,?_,by rw [e.bit]; exact bit,?_⟩
  · rcases pair with ⟨x,_⟩|⟨x,_⟩; exact .inl x; exact .inr x
  · rcases pair with ⟨_,y⟩|⟨_,y⟩; exact .inr y; exact .inl y
  unfold TopSeek.total TopSeek.complete TopSeek.startAt total
  rw [TopSeek.first_eq,TopSeek.first_eq]
  rcases pair with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y,rd _ 44 (.inl rfl),rd _ 0 (.inl rfl),
    rd _ 44 (.inr rfl),rd _ 0 (.inr rfl),assoc]
  · rfl
  · rw [BitVec.add_comm]; rfl

def Dest (b : Word) (l : Level) (n : Nat) (s : MachineState) :=
  s.pc = loc b 300 ∨ (s.pc = TopSeek.loc (loc b 141) 24 ∧ Row l s ∧ n < l.cap)

theorem prepare (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n) :
    ∃ t k, Steps im s k k t ∧ k ≤ 26 ∧ TopSeek.Kept s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ Dest b l n t := by
  obtain ⟨u,x,here,p,keep⟩ := TopSeek.seek code.scan pc v.span
  have nr : TopSeek.root s ≠ true := by
    rw [TopSeek.root,v.frame,v.control.root]; cases l <;> decide
  rw [TopSeek.seekCost,if_neg nr] at x
  rw [TopSeek.seekPC,if_neg nr] at here
  by_cases cap : TopSeek.full s = true
  · rw [if_pos cap] at x here
    refine ⟨u,_,x,by decide,keep,p,.inl ?_⟩
    rw [here,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  have room : n < l.cap := lt_of_le_of_ne v.bound (mt v.full.mpr cap)
  have tip : TopSeek.tip s ≠ true := by
    rw [TopSeek.tip,v.word,v.header.kids]; cases l <;> decide
  rw [if_neg cap] at x here
  rw [if_neg tip] at here
  have a := v.move keep p
  obtain ⟨r,y,next,e⟩ := TopSeek.join code.scan here a.span
  obtain ⟨left,right,bit,sz⟩ := order a e
  have mode : TopSeek.batch u = true := by rw [TopSeek.batch,a.mode]; decide
  have frame := e.frame
  rw [if_pos (by simp [mode])] at frame
  have idx : r.getReg .x13 = w (step l u) := e.step.trans (a.word 24)
  by_cases live : TopSeek.live u = true
  · rw [TopSeek.joinCost,if_pos live] at y
    rw [TopSeek.joinPC,if_pos live] at next
    have eq : step l r = step l u := read_congr e.mem _
    have val : r.getReg .x16 = w (cur l u) := e.cursor.trans (a.word 28)
    have pos := a.data.cursor.resolve_left (by
      intro zero
      have no : TopSeek.field u 28 = 0 := (a.word 28).trans (congrArg w zero)
      rw [TopSeek.live,no] at live
      contradiction)
    refine ⟨r,_,x.trans y,by decide,keep.trans e.toKept,frame.trans p,
      .inr ⟨next,⟨by rw [eq,idx],by rw [eq]; exact pos.1,bit,left,right,?_⟩,room⟩⟩
    rw [val,small pos.2.2.2]; exact pos.2
  rw [TopSeek.joinCost,if_neg live,if_pos mode] at y
  rw [TopSeek.joinPC,if_neg live,if_pos mode] at next
  obtain ⟨t,q,dest,row,ptr,_⟩ := TopSeek.batch_draw code.scan next left.span right.span
  have eq : step l t = step l u := read_congr (row.mem.trans e.mem) _
  refine ⟨t,_,(x.trans y).trans q,by split <;> decide,
    keep.trans (e.toKept.trans row.toKept),row.frame.trans (frame.trans p),?_⟩
  by_cases done : TopSeek.done r = true
  · rw [if_pos done] at dest
    left
    rw [dest,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  rw [if_neg done] at dest
  have bound : step l u < 2984 := by
    rw [TopSeek.done,idx,sz,BitVec.ult,small (by have := a.data.bound; omega)] at done
    have := a.data.length
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_not] at done
    omega
  refine .inr ⟨dest,⟨by rw [eq,row.step,idx],by rw [eq]; exact bound,by rw [row.side]; exact bit,
    by rw [row.other]; exact left,by rw [row.draw]; exact right,?_⟩,room⟩
  rw [ptr]
  have ok := (Child.words (a.move e.toKept frame).data.toArrays _ left).1
  exact ⟨ok.1,ok.2.1,by have := ok.2.2; omega⟩

#print axioms Child.words
#print axioms prepare
end Alias29.U2752.HT3.Resume
