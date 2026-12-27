import HT3FrameFiveTransfer2752
import TopSeekClosedBatch

/-! The finished frame-5 batch returns to seek on frame 4. Test
frame 4's own capacity and the completed lengths of frames 8 and 9
using values read before any frame-5 writes. -/
namespace Alias29.U2752.HT3.FrameFive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors)
open TopCombine (loc)
open Grandchild (Installed)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {im : Image} {b ra : Word}
variable {ys : Items} {c : ExecCost} {z : Sizes}

def total (s : MachineState) : Word :=
  ((w (read s 0x9222c) - w (read s 0x92200)) +
    (w (read s 0x9226c) - w (read s 0x92240))) >>> (5 : Nat)

def Closed (s : MachineState) (z : Sizes) :=
  z.old4 = 1492 ∨ (read s 0x9211c = 0 ∧ (total s).toNat ≤ (w (read s 0x92118)).toNat)

def dispatch (z : Sizes) := if z.old4 = 1492 then 4 else 25

variable {n : Nat}

theorem Saved.word (a : Saved s t z n) (off : Nat) (ok : Outside (0x92100+off)) :
    TopSeek.field t off = w (read s (0x92100+off)) := by
  rw [TopSeek.field,a.frame]
  exact (Loop.field t 0x92100 (by decide) (by decide) off).trans (congrArg w (a.mem _ ok))

theorem Saved.full (a : Saved s t z n) (h : Header s) (v : Input s z) :
    TopSeek.full t = true ↔ z.old4 = 1492 := by
  have fin : TopSeek.field t 4 = w (0x1bc870+32*z.old4) :=
    (a.word 4 (by decide)).trans (congrArg w v.count4)
  have lim : TopSeek.field t 8 = w 0x1c82f0 :=
    (a.word 8 (by decide)).trans (congrArg w h.limit4)
  have := z.four
  rw [TopSeek.full,fin,lim,BitVec.ult,small (by omega),small (by decide),
    Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem Saved.childTotal (a : Saved s t z n) :
    TopSeek.childTotal t 0x92200 = total s := by
  have rd (p off : Nat) (al : p%8=0) (hi : p ≤ 2^24) (ok : Outside (p+off)) :
      TopSeek.word t (w p) off = w (read s (p+off)) :=
    (Loop.field t p al hi off).trans (congrArg w (a.mem _ ok))
  change ((TopSeek.word t (w 0x92200) 44 - TopSeek.word t (w 0x92200) 0) +
    (TopSeek.word t (w 0x92240) 44 - TopSeek.word t (w 0x92240) 0)) >>> (5 : Nat) = _
  rw [rd _ _ (by decide) (by decide) (by decide),rd _ _ (by decide) (by decide) (by decide),
    rd _ _ (by decide) (by decide) (by decide),rd _ _ (by decide) (by decide) (by decide)]
  rfl

theorem seek (code : Matched.Blocks im b) (pc : t.pc = loc b 141)
    (p : Installed s ra) (h : Header s) (v : Input s z) (a : Saved s t z n)
    (closed : Closed s z) :
    ∃ u, Steps im t (dispatch z) (dispatch z) u ∧ u.pc = loc b 300 ∧
      Saved s u z n ∧ TopSeek.Kept t u := by
  obtain ⟨_,_,heap,same⟩ := p.previous
  have kids : TopSeek.field t 16 = 0x92200 :=
    (a.word 16 (by decide)).trans (congrArg w (Grandchild.header heap same).kids)
  have nr : t.getReg .x4 ≠ t.getReg .x6 := by
    rw [a.frame,a.regs _ (by decide),p.initial.control.root]; decide
  have cap := a.full h v
  obtain ⟨u,st,here,frame,keep⟩ := TopSeek.seek_closed_batch code.scan pc
    (by rw [a.frame]; unfold TopSeek.Span; decide) nr (by rw [a.mode]; decide)
    kids (by decide) (by unfold TopSeek.Span; decide) (by unfold TopSeek.Span; decide) (by
      rcases closed with full|⟨idle,bound⟩
      · exact .inl (cap.mpr full)
      exact .inr ⟨(a.word 28 (by decide)).trans (congrArg w idle),
        by rw [a.childTotal,a.word 24 (by decide)]; exact bound⟩)
  rw [if_congr cap rfl rfl] at st
  refine ⟨u,st,?_,a.move keep frame,keep⟩
  rw [here,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl

/-- From the actual frame-5 output to the frame-4 handler. The
filter determines the length. The old END supplies COMPLETE. -/
theorem handoff (code : Matched.Blocks im b) (p : Installed s ra) (h : Header s)
    (v : Input s z) (four : Closed s z) (three : Grandchild.Closed s (z.next 0 (by decide)))
    (out : Batch im b z s t ys c) :
    ∃ u, Steps im t (dispatch z) (dispatch z) u ∧ u.pc = loc b 300 ∧
      Installed u ra ∧ ∃ le : (survivors ys).length ≤ 1492,
        Grandchild.Input u (z.next (survivors ys).length le) ∧
        Grandchild.Closed u (z.next (survivors ys).length le) := by
  obtain ⟨pc,a⟩ := transfer p out
  obtain ⟨u,st,here,next,_⟩ := seek code pc p h v a four
  exact ⟨u,st,here,next.mem.installed p next.regs,next.count,next.input v,next.closed three⟩

#print axioms Saved.childTotal
#print axioms seek
#print axioms handoff
end Alias29.U2752.HT3.FrameFive
