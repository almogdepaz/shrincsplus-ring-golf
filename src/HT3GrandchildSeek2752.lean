import HT3GrandchildTransfer2752

/-! Connect the return from frame 4 to full on frame 3. When the
record area still has space, the fresh draw checks the two completed
child lengths, independently of the low bit of STEP. -/
namespace Alias29.U2752.HT3.Grandchild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (Initial Slots Incoming)
open PendingRead (cur Address Ready)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {init before : MachineState} {n i j : Nat}

variable {z : Sizes}

def dispatch (z : Sizes) := if z.r = 7183 then 4 else 25

theorem AtThree.word (p : AtThree s ra z n) (off : Nat) :
    TopSeek.field s off = w (read s (0x920c0+off)) := by
  rw [TopSeek.field,p.frame]
  exact Loop.field _ 0x920c0 (by decide) (by decide) _

theorem AtThree.full (p : AtThree s ra z n) : TopSeek.full s = true ↔ z.r = 7183 := by
  have x : TopSeek.field s 4 = w (0x13e438+32*z.r) :=
    (p.word 4).trans (congrArg w p.earlier.count3)
  have y : TopSeek.field s 8 = w 0x176618 := (p.word 8).trans (congrArg w p.limit)
  have := z.three
  rw [TopSeek.full,x,y,BitVec.ult,small (by omega),small (by decide),Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem AtThree.kids (p : AtThree s ra z n) : TopSeek.field s 16 = 0x92180 :=
  (p.word 16).trans (congrArg w p.initial.staticWords.kids3)

theorem AtThree.draw (p : AtThree s ra z n) (e : TopSeek.Children s t)
    (bound : (total s).toNat ≤ (w (read s 0x920d8)).toNat) :
    TopSeek.Span (t.getReg .x8) 64 ∧ TopSeek.Span (t.getReg .x9) 64 ∧ TopSeek.done t = true := by
  have order : (t.getReg .x8 = 0x92180 ∧ t.getReg .x9 = 0x921c0) ∨
      (t.getReg .x8 = 0x921c0 ∧ t.getReg .x9 = 0x92180) := by
    have bit : (TopSeek.field s 24 &&& (1 : Word)) =
        BitVec.setWidth 64 (BitVec.ofBool ((TopSeek.field s 24).getLsbD 0)) :=
      BitVec.and_one_eq_setWidth_ofBool_getLsbD
    rw [e.partner,e.drawn,TopSeek.other,TopSeek.draw,p.kids,TopSeek.offset,TopSeek.side,bit]
    cases (TopSeek.field s 24).getLsbD 0 <;> decide
  have sum : TopSeek.total t = total s := by
    have assoc (x y z : Word) : x + y - z = x + (y - z) := by
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have left (off : Nat) : TopSeek.word t 0x92180 off = w (read s (0x92180+off)) :=
      (Loop.field t 0x92180 (by decide) (by decide) off).trans (congrArg w (read_congr e.mem _))
    have right (off : Nat) : TopSeek.word t 0x921c0 off = w (read s (0x921c0+off)) :=
      (Loop.field t 0x921c0 (by decide) (by decide) off).trans (congrArg w (read_congr e.mem _))
    unfold TopSeek.total TopSeek.complete TopSeek.startAt total
    rw [TopSeek.first_eq,TopSeek.first_eq]
    rcases order with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,left 44,left 0,right 44,right 0,assoc]
    · rw [x,y,left 44,left 0,right 44,right 0,assoc,BitVec.add_comm]
  have done : TopSeek.done t = true := by
    rw [TopSeek.done,sum,e.step,p.word,BitVec.ult,decide_eq_false (Nat.not_lt.mpr bound)]
    rfl
  rcases order with ⟨x,y⟩|⟨x,y⟩ <;>
    exact ⟨by rw [x]; unfold TopSeek.Span; decide,by rw [y]; unfold TopSeek.Span; decide,done⟩

theorem seek (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (p : AtThree s ra z n) (closed : Closed s z) :
    ∃ t, Steps im s (dispatch z) (dispatch z) t ∧ t.pc = loc b 300 ∧ AtThree t ra z n ∧
      TopSeek.Kept s t := by
  obtain ⟨u,st,here,frame,keep⟩ := TopSeek.seek code.scan pc
    (by rw [p.frame]; unfold TopSeek.Span; decide)
  have diff : TopSeek.root s ≠ true := by
    rw [TopSeek.root,p.frame,p.initial.control.root]; decide
  rw [TopSeek.seekCost,if_neg diff] at st
  rw [TopSeek.seekPC,if_neg diff] at here
  by_cases eq : z.r = 7183
  · rw [if_pos (p.full.mpr eq)] at st here
    rw [dispatch,if_pos eq]
    refine ⟨u,st,?_,p.move keep frame,keep⟩
    rw [here,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  rw [if_neg (mt p.full.mp eq)] at st here
  rw [if_neg (by rw [TopSeek.tip,p.kids]; decide)] at here
  have mem : Mem s u := fun q _ _ _ _ _ _ _ => read_congr keep.mem q
  have a := p.move keep frame
  obtain ⟨zero,bound⟩ := (mem.closed closed).resolve_left eq
  obtain ⟨r,x,next,e⟩ := TopSeek.join code.scan here
    (by rw [a.frame]; unfold TopSeek.Span; decide)
  have idle : TopSeek.live u = false := by
    have val : TopSeek.field u 28 = 0 := (a.word 28).trans (congrArg w zero)
    rw [TopSeek.live,val]; decide
  have mode : TopSeek.batch u = true := by rw [TopSeek.batch,a.mode]; decide
  simp only [TopSeek.joinCost,TopSeek.joinPC,idle,mode,Bool.false_eq_true,if_false,if_true] at x next
  obtain ⟨l,q,done⟩ := a.draw e bound
  obtain ⟨t,y,dest,row,_⟩ := TopSeek.batch_draw code.scan next l q
  rw [if_pos done] at y dest
  have child := e.frame
  rw [if_pos (by simp [mode])] at child
  have kept := e.toKept.trans row.toKept
  rw [dispatch,if_neg eq]
  refine ⟨t,(st.trans x).trans y,?_,a.move kept (row.frame.trans child),keep.trans kept⟩
  rw [dest,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl

#print axioms AtThree.draw
#print axioms seek
end Alias29.U2752.HT3.Grandchild
