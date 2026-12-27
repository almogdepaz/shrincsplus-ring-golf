import HT3BeforeSeek2752

/-! Execute frame 3 through the full entry on frame 2. Every possible
result supplies the frame-2 premises and the filtered right list. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OracleComp
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

variable {s t u v : MachineState} {im : Image} {b ra : Word}

variable {z : Counts} {n : Nat} {init before : MachineState}
variable {ys : Items} {c : ExecCost}

def front (z : Counts) := Loop.budget z.three 7183 + dispatch z

structure Handoff (im : Image) (b ra : Word) (z : Counts) (s t : MachineState)
    (ys : Items) (c : ExecCost) : Prop extends AtTwo t ra z (survivors ys).length where
  pc : t.pc = loc b 300
  blocks : c.blocks ≤ 7183
  calls : c.calls = c.blocks
  price : c.cycles = c.steps + 147*c.blocks
  path : ∃ u d, Loop.Batch im b z.three 0x92040 524288 s u ys d ∧
    Steps im u (dispatch z) (dispatch z) t ∧ TopSeek.Kept u t ∧
    c = d.add ⟨dispatch z,dispatch z,0,0⟩

theorem Handoff.inputs (a : Handoff im b ra z s t ys c) :
    Loop.Input z.two 0x92040 524288 t ∧
      Last.Context t z.two ra 0x1ae7f8 (survivors ys).length :=
  ⟨a.headers.left a.control a.pending a.frame (by rw [a.mode]; decide),
    ⟨rfl,le_rfl,a.control.root,a.control.link,a.headers.root,a.headers.out3,a.used,
      show 0x1373fc ≤ 0x1ae7f8 by decide,a.right⟩⟩

theorem Handoff.keygen (a : Handoff Keygen.Image2752.image 0x1148 0x1020 z s t ys c)
    (heap : Frames.Heap 823 init before) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel t)).compressions
      ≤ 7186 := by
  obtain ⟨fields,h⟩ := a.toAtTwo.installed heap
  exact Last.keygen_bound heap fields a.pc h hash fuel

/-- Extend the reported endpoint with the read-only seek. The value on
inputs outside the batch postcondition is immaterial. -/
private theorem target (code : Matched.Blocks im b) (h : Initial s ra) (a : Incoming s z)
    (closed : Closed s z) (w : MachineState × Items) :
    ∃ t, ∀ c, Loop.Batch im b z.three 0x92040 524288 s w.1 w.2 c →
      Steps im w.1 (dispatch z) (dispatch z) t ∧
      Handoff im b ra z s t w.2 (c.add ⟨dispatch z,dispatch z,0,0⟩) := by
  by_cases possible : ∃ c, Loop.Batch im b z.three 0x92040 524288 s w.1 w.2 c
  · obtain ⟨_,out⟩ := possible
    obtain ⟨here,two,mem⟩ := transfer h a out
    obtain ⟨t,steps,pc,live,keep⟩ := seek two code here (mem.closed closed)
    refine ⟨t,fun c run => ⟨steps,live,pc,?_,?_,?_,w.1,c,run,steps,keep,rfl⟩⟩
    · exact run.blocks
    · exact run.calls
    · simp only [ExecCost.add,Nat.add_zero,run.cycles]
      omega
  · exact ⟨w.1,fun c run => False.elim (possible ⟨c,run⟩)⟩

theorem handoff (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (h : Initial s ra) (a : Incoming s z) (closed : Closed s z) :
    Last.Reports im s (front z) (Handoff im b ra z s) := by
  obtain ⟨eval,sim⟩ := Last.batch code pc (h.right a)
  choose next post using target code h a closed
  let after : MachineState × Items → MachineState × Items := fun x => (next x,x.2)
  refine ⟨_,SimRun.then_steps_var (M := dispatch z) (SimRun.map after sim) ?_⟩
  rintro t _ c ⟨w,⟨rfl,out⟩,rfl⟩ _
  obtain ⟨st,res⟩ := post w c out
  exact ⟨_,_,_,le_rfl,st,rfl,res⟩

#print axioms Handoff.inputs
#print axioms Handoff.keygen
#print axioms handoff
end Alias29.U2752.HT3.Before
