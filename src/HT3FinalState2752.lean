import HT3LoopFull2752

/-! A state-reporting simulation. The final pointers and flags do not
determine the values read by the root. Expose the actual machine state
to the next oracle computation, including on every adaptive branch. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items filterCost)
open TopCombine (loc)
open Loop (Layout Bounds Live Post price)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1350000

variable {im : Image} {b : Word} {s t : MachineState} {g : Loop.Layout}
variable {p m n i j k w fuel limit : Nat} {xs ys : Items}
variable {P Q : MachineState → Items → ExecCost → Prop}

def Reports (im : Image) (s : MachineState) (limit : Nat)
    (P : MachineState → Items → ExecCost → Prop) :=
  ∃ eval : OracleComp HashSpec (MachineState × Items),
    SimRun im s eval limit (fun t a c => t = a.1 ∧ P t a.2 c)

theorem Reports.endAt (st : Steps im s k w t) (le : k ≤ limit)
    (out : P t xs ⟨k,w,0,0⟩) : Reports im s limit P := by
  refine ⟨_,(SimRun.of_steps_val (t,xs) st).conseq le ?_⟩
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact ⟨rfl,out⟩

theorem Reports.before {bound : Nat} (st : Steps im s k w t) (tail : Reports im t limit P)
    (le : k+limit ≤ bound) (out : ∀ u xs c, P u xs c → Q u xs ((ExecCost.mk k w 0 0).add c)) :
    Reports im s bound Q := by
  obtain ⟨eval,sim⟩ := tail
  refine ⟨_,(SimRun.steps_then st sim).conseq le ?_⟩
  rintro u a _ ⟨c,⟨eq,post⟩,_,rfl⟩ _
  exact ⟨eq,out u a.2 c post⟩

theorem Reports.ask {bound : Nat} (call : TopHash.Call im s t 13 (TopHash.pairWords s))
    (le : 14+limit ≤ bound)
    (tail : ∀ a, Reports im (writeHash t a) limit
      (fun u xs c => P u xs ((ExecCost.mk 14 143 1 1).add c))) :
    Reports im s bound P := by
  unfold Reports at tail
  choose next cont using tail
  have chain := SimRun.bind (ideal₂ := next) (m₂ := limit)
    (P₂ := fun _ _ c u result d => u = result.1 ∧ P u result.2 (c.add d)) call.sim
    (by rintro _ a _ ⟨rfl,rfl⟩ _; exact cont a)
  refine ⟨_,chain.conseq le ?_⟩
  rintro _ _ _ ⟨_,_,_,_,_,_,post,_,rfl⟩ _
  exact post

abbrev Walk (im : Image) (b : Word) (g : Loop.Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  Reports im s (price g fuel (g.cap-xs.length)) (Post im b g p m n fuel s xs)

theorem filter (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : TopBatch.Next.Ready g s xs) (fields : Loop.Fields g p m n s) (fuel : Nat) :
    Walk im b g p m n fuel s xs := by
  obtain ⟨t,run,le,done,_,frame⟩ := TopBatch.Next.finish code.batch v pc
  have x6 := done.regs .x6 (by decide)
  have keep : RegsPreserved Loop.changed s t :=
    fun q ne => done.regs q (fun e => ne
      ((by decide : ∀ r ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],r ∈ Loop.changed) _ e))
  refine Reports.endAt (xs := xs) run (by unfold price; omega) ?_
  refine ⟨⟨by rw [done.pc,x6,TopBatch.combinePC],done.cursor,
    by rw [done.mode,v.ctl.mode,x6],done.used,done.data,v.size,?_,rfl,rfl⟩,
    keep,Loop.ordinary frame,Nat.zero_le _,?_,.finish pc v fields run done⟩
  · have := g.frame.2.1
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans fields.endEq
  · change filterCost s g.f xs ≤ price g fuel 0
    unfold price; omega

theorem turn (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k t) (le : k ≤ 7*g.r+16) (act : TopBatch.Next.Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s t) (frame : Loop.Keep g s t)
    (cont : Walk im b g p m n fuel t ys) : Walk im b g p m n (fuel+1) s xs := by
  have size := act.extendsList.length_le
  have mono := Nat.mul_le_mul_left (7*(g.r+g.cap)+58)
    (show g.cap-ys.length ≤ g.cap-xs.length by omega)
  refine Reports.before run cont (by unfold price; rw [Nat.mul_succ]; omega) ?_
  intro u zs c out
  have cy := out.cycles
  have limit := out.blocks
  have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,?_,?_,?_⟩,
    regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,?_,?_,
    .turn pc v run act out.trace⟩
  · simpa only [ExecCost.add,Nat.zero_add] using out.endEq
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; rw [out.calls]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add]
    unfold price at bound ⊢
    rw [Nat.mul_succ]; omega

#print axioms Reports.ask
#print axioms filter
#print axioms turn
end Alias29.U2752.HT3.Last
