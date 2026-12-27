import TopSeekRows

/-! A nonroot batch with no remaining draw follows the same branch
to full as a batch with no record space. The STEP low bit orders the
two children but cancels out of the completion test. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable {im : Image} {base x : Word} {s t : MachineState}

/-- Sum of the completed lengths in the two consecutive frames.
The shift counts 32-byte records. -/
def childTotal (s : MachineState) (x : Word) : Word :=
  ((word s x 44 - word s x 0) +
   (word s (x+64) 44 - word s (x+64) 0)) >>> (5 : Nat)

private theorem exhausted_draw (e : Children s t) (kids : field s 16 = x)
    (left : Span x 64) (right : Span (x+64) 64)
    (bound : (childTotal s x).toNat ≤ (field s 24).toNat) :
    Span (t.getReg .x8) 64 ∧ Span (t.getReg .x9) 64 ∧ done t = true := by
  have order : (t.getReg .x8 = x ∧ t.getReg .x9 = x+64) ∨
      (t.getReg .x8 = x+64 ∧ t.getReg .x9 = x) := by
    have bit : (field s 24 &&& (1 : Word)) =
        BitVec.setWidth 64 (BitVec.ofBool ((field s 24).getLsbD 0)) :=
      BitVec.and_one_eq_setWidth_ofBool_getLsbD
    rw [e.partner,e.drawn,other,draw,kids,offset,side,bit]
    cases (field s 24).getLsbD 0 <;> simp
  have rd (p : Word) (i : Nat) : word t p i = word s p i := by
    rw [word,word,MachineState.getMem,MachineState.getMem,e.mem]
  have sum : total t = childTotal s x := by
    have assoc (a b c : Word) : a + b - c = a + (b-c) := by
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    unfold total complete startAt childTotal
    rw [first_eq,first_eq,rd,rd,rd,rd,assoc]
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    · rw [l,r,BitVec.add_comm]
  have finish : done t = true := by
    rw [done,e.step,sum,BitVec.ult,decide_eq_false (Nat.not_lt.mpr bound)]
    rfl
  rcases order with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  exacts [⟨left,right,finish⟩,⟨right,left,finish⟩]

theorem seek_closed_batch (codeAt : CodeAt im base code) (pc : s.pc = base)
    (span : Span (s.getReg .x4) 64) (nr : s.getReg .x4 ≠ s.getReg .x6)
    (mode : s.getReg .x7 ≠ 0) (kids : field s 16 = x) (nonzero : x ≠ 0)
    (left : Span x 64) (right : Span (x+64) 64)
    (closed : full s = true ∨ (field s 28 = 0 ∧ (childTotal s x).toNat ≤ (field s 24).toNat)) :
    let k := if full s then 4 else 25
    ∃ t, Steps im s k k t ∧ t.pc = loc base 159 ∧ t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  obtain ⟨u,st,here,frame,keep⟩ := seek codeAt pc span
  have diff : root s ≠ true := by rw [root]; exact fun e => nr (eq_of_beq e)
  rw [seekCost,if_neg diff] at st
  rw [seekPC,if_neg diff] at here
  by_cases cap : full s = true
  · rw [if_pos cap] at st here
    exact ⟨u,by simpa only [cap,if_true] using st,here,frame,keep⟩
  have inner : tip s ≠ true := by rw [tip,kids]; exact fun e => nonzero (eq_of_beq e)
  rw [if_neg cap] at st here
  rw [if_neg inner] at here
  obtain ⟨cur,bound⟩ := closed.resolve_left cap
  have same (i : Nat) : field u i = field s i := by
    rw [field,field,frame,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  have totalEq : childTotal u x = childTotal s x := by
    simp only [childTotal,word,MachineState.getMem,keep.mem]
  obtain ⟨v,a,next,e⟩ := join codeAt here (by rw [frame]; exact span)
  have idle : live u = false := by rw [live,same,cur]; decide
  have active : batch u = true := by rw [batch,keep.regs _ (by decide)]; exact bne_iff_ne.mpr mode
  simp only [joinCost,joinPC,idle,active,Bool.false_eq_true,if_false,if_true] at a next
  obtain ⟨l,r,done⟩ := exhausted_draw e ((same 16).trans kids) left right (by
    rw [totalEq,same]; exact bound)
  obtain ⟨t,b,dest,row,_⟩ := batch_draw codeAt next l r
  rw [if_pos done] at b dest
  have child := e.frame
  rw [if_pos (by simp [active])] at child
  simp only [if_neg cap]
  exact ⟨t,(st.trans a).trans b,dest,row.frame.trans (child.trans frame),
    keep.trans (e.toKept.trans row.toKept)⟩

#print axioms seek_closed_batch
end Alias29.U2752.TopSeek
