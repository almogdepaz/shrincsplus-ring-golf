import HT3BeforeDraw2752

/-! Return from the preceding filtered batch to the last internal
batch. Exact step counts for both paths into full. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

variable {s t u v : MachineState} {im : Image} {b ra : Word}

variable {z : Counts} {n : Nat} {init before : MachineState}

def dispatch (z : Counts) := if z.k = 7183 then 4 else 25

theorem AtTwo.full (a : AtTwo s ra z n) : TopSeek.full s = true ↔ z.k = 7183 := by
  have e : TopSeek.field s 4 = w (0xc0000+32*z.k) := (a.word 4).trans (congrArg w a.pending.count)
  have f : TopSeek.field s 8 = w 0xf81e0 := (a.word 8).trans (congrArg w a.headers.limit2)
  have := z.left
  rw [TopSeek.full,e,f,BitVec.ult,small (by omega),small (by decide),Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem AtTwo.noTip (a : AtTwo s ra z n) : TopSeek.tip s ≠ true := by
  have kids : TopSeek.field s 16 = 0x92100 := (a.word 16).trans (congrArg w a.headers.kids2)
  rw [TopSeek.tip,kids]
  decide

theorem AtTwo.endDraw (a : AtTwo s ra z n) (code : Matched.Blocks im b)
    (pc : s.pc = TopSeek.loc (loc b 141) 6) (cur : read s 0x9209c = 0)
    (bound : (total s).toNat ≤ (w (read s 0x92098)).toNat) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = loc b 300 ∧ AtTwo t ra z n ∧ TopSeek.Kept s t := by
  obtain ⟨u,x,here,e⟩ := TopSeek.join code.scan pc (by rw [a.frame]; unfold TopSeek.Span; decide)
  have idle : TopSeek.live s = false := by
    have val : TopSeek.field s 28 = 0 := (a.word 28).trans (congrArg w cur)
    rw [TopSeek.live,val]; decide
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,a.mode]; decide
  simp only [TopSeek.joinCost,TopSeek.joinPC,idle,mode,Bool.false_eq_true,if_false,if_true] at x here
  obtain ⟨p,q,done⟩ := a.draw e bound
  obtain ⟨t,y,pc',row,_⟩ := TopSeek.batch_draw code.scan here p q
  rw [if_pos done] at y pc'
  have frame := e.frame
  rw [if_pos (by simp [mode])] at frame
  have keep := e.toKept.trans row.toKept
  refine ⟨t,x.trans y,?_,a.move keep (row.frame.trans frame),keep⟩
  rw [pc',TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl

theorem seek (a : AtTwo s ra z n) (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (closed : Closed s z) :
    ∃ t, Steps im s (dispatch z) (dispatch z) t ∧ t.pc = loc b 300 ∧
      AtTwo t ra z n ∧ TopSeek.Kept s t := by
  obtain ⟨u,st,here,frame,keep⟩ := TopSeek.seek code.scan pc
    (by rw [a.frame]; unfold TopSeek.Span; decide)
  have diff : TopSeek.root s ≠ true := by rw [TopSeek.root,a.frame,a.control.root]; decide
  rw [TopSeek.seekCost,if_neg diff] at st
  rw [TopSeek.seekPC,if_neg diff] at here
  by_cases eq : z.k = 7183
  · rw [if_pos (a.full.mpr eq)] at st here
    rw [dispatch,if_pos eq]
    refine ⟨u,st,?_,a.move keep frame,keep⟩
    rw [here,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  rw [if_neg (mt a.full.mp eq)] at st here
  rw [if_neg a.noTip] at here
  obtain ⟨cur,limit⟩ := ((keptOutside keep).closed closed).resolve_left eq
  obtain ⟨t,y,next,two,e⟩ := (a.move keep frame).endDraw code here cur limit
  rw [dispatch,if_neg eq]
  exact ⟨t,st.trans y,next,two,keep.trans e⟩

theorem AtTwo.installed (a : AtTwo s ra z n) (heap : Frames.Heap 823 init before) :
    Last.Installed before s ra n ∧ Loop.Input z.two 0x92040 524288 s := by
  refine ⟨⟨a.frame,a.control.root,a.control.link,?_,a.used,a.right⟩,
    a.headers.left a.control a.pending a.frame (by rw [a.mode]; decide)⟩
  have f := (Before.headers heap).1
  intro q mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact a.headers.root.trans f.root.symm
  · exact a.headers.start2.trans f.start2.symm
  · exact a.headers.out2.trans f.out2.symm
  · exact a.headers.stop2.trans f.stop2.symm
  · exact a.headers.out3.trans f.out3.symm

#print axioms seek
#print axioms AtTwo.installed
end Alias29.U2752.HT3.Before
