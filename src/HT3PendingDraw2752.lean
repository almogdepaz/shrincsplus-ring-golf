import HT3PendingData2752

/-! Enter the read loop on a suspended row or a fresh batch draw.
Either ordering of the child frames yields aligned addresses. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}

def kid (p : Word) := p = 0x92100 ∨ p = 0x92140

structure Row (s : MachineState) : Prop where
  index : s.getReg .x13 = w (step s)
  bound : step s < 2984
  side : s.getReg .x14 = 0 ∨ s.getReg .x14 = 1
  other : kid (s.getReg .x8)
  draw : kid (s.getReg .x9)
  ptr : Address (s.getReg .x16).toNat

theorem kid.span {p : Word} (a : kid p) : TopSeek.Span p 64 := by
  cases a <;> subst p <;> unfold TopSeek.Span <;> decide

theorem kid.words (a : Ready s) (r : Reg) (h : kid (s.getReg r)) :
    Address (TopSeek.startAt s r).toNat ∧ Address (TopSeek.complete s r).toNat := by
  have showAddr (x q : Nat) (al : x%8=0) (hi : x ≤ 2^24)
      (valid : Address (read s (x+q))) : Address (TopSeek.word s (w x) q).toNat := by
    rw [Loop.field _ _ al hi,small valid.2.2]; exact valid
  rw [TopSeek.startAt,TopSeek.first_eq,TopSeek.complete]
  rcases h with eq|eq <;> rw [eq]
  · exact ⟨showAddr 0x92100 0 (by decide) (by decide) a.a,
      showAddr 0x92100 44 (by decide) (by decide) a.c⟩
  · exact ⟨showAddr 0x92140 0 (by decide) (by decide) a.b,
      showAddr 0x92140 44 (by decide) (by decide) a.d⟩

theorem need (a : Ready s) (h : ¬ Before.Closed s z) : step s < 2984 ∧ z.k < 7183 := by
  have := z.left
  have : z.k ≠ 7183 := fun eq => h (.inl eq)
  refine ⟨?_,by omega⟩
  rcases a.cursor with empty|active
  · by_contra bad
    apply h
    refine .inr ⟨empty,?_⟩
    change (Before.total s).toNat ≤ (w (step s)).toNat
    have := a.smallStep
    rw [small (by omega)]
    have := a.total
    omega
  · exact active.1

private theorem order (v : AtTwo s ra z n) (a : Ready s) (h : ¬ Before.Closed s z)
    (e : TopSeek.Children s t) :
    AtTwo t ra z n ∧ Ready t ∧
    t.getReg .x13 = w (step t) ∧ step t < 2984 ∧ (t.getReg .x14 = 0 ∨ t.getReg .x14 = 1) ∧
    kid (t.getReg .x8) ∧ kid (t.getReg .x9) := by
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,v.mode]; decide
  have stepEq : step t = step s := read_congr e.mem _
  have bit : (TopSeek.field s 24 &&& (1 : Word)) =
      BitVec.setWidth 64 (BitVec.ofBool ((TopSeek.field s 24).getLsbD 0)) :=
    BitVec.and_one_eq_setWidth_ofBool_getLsbD
  have side : t.getReg .x14 = 0 ∨ t.getReg .x14 = 1 := by
    rw [e.bit,TopSeek.side,bit]
    cases (TopSeek.field s 24).getLsbD 0 <;> decide
  refine ⟨v.move e.toKept (by rw [e.frame,if_pos (by simp [mode])]),a.move e.toKept,
    by rw [e.step,v.word,stepEq]; rfl,stepEq.symm ▸ (need a h).1,side,?_⟩
  rcases v.children e with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨.inl x,.inr y⟩
  · exact ⟨.inr x,.inl y⟩

def Dest (b : Word) (s : MachineState) :=
  s.pc = loc b 300 ∨ (s.pc = TopSeek.loc (loc b 141) 24 ∧ Row s)

theorem prepare (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : AtTwo s ra z n) (a : Ready s) (h : ¬ Before.Closed s z) :
    ∃ t k, Steps im s k k t ∧ k ≤ 26 ∧ AtTwo t ra z n ∧ Ready t ∧
      step t = step s ∧ Dest b t := by
  obtain ⟨u,x,here,p,kept⟩ := TopSeek.seek code.scan pc
    (by rw [v.frame]; unfold TopSeek.Span; decide)
  have diff : TopSeek.root s ≠ true := by rw [TopSeek.root,v.frame,v.control.root]; decide
  have space : TopSeek.full s ≠ true := fun eq => h (.inl (v.full.mp eq))
  rw [TopSeek.seekCost,if_neg diff,if_neg space] at x
  rw [TopSeek.seekPC,if_neg diff,if_neg space,if_neg v.noTip] at here
  have frame := v.move kept p
  have data := a.move kept
  obtain ⟨r,y,next,e⟩ := TopSeek.join code.scan here
    (by rw [frame.frame]; unfold TopSeek.Span; decide)
  have openU : ¬ Before.Closed u z := by
    have reverse : Before.Outside u s := fun q _ _ _ _ _ _ _ => read_congr kept.mem.symm q
    exact fun bad => h (reverse.closed bad)
  obtain ⟨f,d,idx,lt,bit,left,right⟩ := order frame data openU e
  have mode : TopSeek.batch u = true := by rw [TopSeek.batch,frame.mode]; decide
  have eq : step r = step s := read_congr (e.mem.trans kept.mem) _
  by_cases live : TopSeek.live u = true
  · rw [TopSeek.joinCost,if_pos live] at y
    rw [TopSeek.joinPC,if_pos live] at next
    refine ⟨r,_,x.trans y,by decide,f,d,eq,.inr ⟨next,idx,lt,bit,left,right,?_⟩⟩
    have val : r.getReg .x16 = w (cur u) := e.cursor.trans (frame.word 28)
    have pos := data.cursor.resolve_left (by
      intro zero
      have no : TopSeek.field u 28 = 0 := (frame.word 28).trans (congrArg w zero)
      rw [TopSeek.live,no] at live
      contradiction)
    rw [val,small pos.2.2.2]; exact pos.2
  rw [TopSeek.joinCost,if_neg live,if_pos mode] at y
  rw [TopSeek.joinPC,if_neg live,if_pos mode] at next
  obtain ⟨t,wit,dest,row,ptr,_⟩ := TopSeek.batch_draw code.scan next left.span right.span
  have st : step t = step r := read_congr row.mem _
  refine ⟨t,_,(x.trans y).trans wit,by split <;> decide,f.move row.toKept row.frame,
    d.move row.toKept,st.trans eq,?_⟩
  by_cases done : TopSeek.done r = true
  · rw [if_pos done] at dest
    left
    rw [dest,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  · rw [if_neg done] at dest
    exact .inr ⟨dest,row.step.trans (idx.trans (congrArg w st.symm)),st.symm ▸ lt,
      by rw [row.side]; exact bit,by rw [row.other]; exact left,by rw [row.draw]; exact right,
      by rw [ptr]; exact (kid.words d _ left).1⟩

#print axioms prepare
end Alias29.U2752.HT3.PendingRead
