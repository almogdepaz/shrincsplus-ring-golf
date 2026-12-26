import HT3LoopReply2752
import HT3LoopStep2752

/-! A comparison consumes one turn. A fresh insertion additionally
consumes one output slot. No charge for a query on a reused pair. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w read survivors filterCost)
open TopBatch.Next (Ready Action)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1250000

variable {im : Image} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

def price (g : Layout) (fuel fresh : Nat) :=
  (7*g.r+16)*fuel + (7*(g.r+g.cap)+58)*fresh + (8*g.cap+10)

/-- Record the branch-specific actions, actual replies and final
filter input. Each answer determines the next table and TWIN flags. -/
inductive History (im : Image) (b : Word) (g : Layout) (p m : Nat) :
    Nat → MachineState → Items → MachineState → Items → ExecCost → Prop where
  | finish {n : Nat} {s t : MachineState} {xs : Items}
      (pc : s.pc = loc b 351) (ready : Ready g s xs) (fields : Fields g p m n s)
      (run : Steps im s (filterCost s g.f xs) (filterCost s g.f xs) t)
      (exit : TopBatch.Filtered (loc b 300) s t g.f g.d xs) :
      History im b g p m n s xs t xs ⟨filterCost s g.f xs,filterCost s g.f xs,0,0⟩
  | turn {n i j k : Nat} {s u t : MachineState} {xs ys zs : Items} {c : ExecCost}
      (pc : s.pc = loc b 324) (live : Live g p m n s xs i j) (run : Steps im s k k u)
      (action : Action g s xs i j ys k) (rest : History im b g p m n u ys t zs c) :
      History im b g p m n s xs t zs ((ExecCost.mk k k 0 0).add c)
  | insert {n i j k : Nat} {s u t : MachineState} {xs ys : Items} {c : ExecCost}
      (pc : s.pc = loc b 240) (live : Live g p m n s xs i j) (pair : TopHash.PairReady s)
      (call : TopHash.Call im s (TopHash.pairState s (loc b 206)) 13 (TopHash.pairWords s))
      (a : BitVec 256) (reply : Steps im (writeHash (TopHash.pairState s (loc b 206)) a) k (k+18) u)
      (saved : Matched.Appended b s u a n m)
      (cost : ∃ z ≤ 7*n+8, k = 29+z+Matched.writeCost s)
      (rest : History im b g p m (n+1) u (refresh u xs (g.a+32*n)) t ys c) :
      History im b g p m n s xs t ys
        ((ExecCost.mk 14 143 1 1).add ((ExecCost.mk k (k+18) 0 0).add c))

structure Result (b : Word) (g : Layout) (n : Nat) (t : MachineState) (ys : Items)
    (c : ExecCost) : Prop where
  pc : t.pc = (if w (g.f-64) = t.getReg .x6 then loc b 318 else TopBatch.seek (loc b 300))
  cursor : t.getReg .x4 = w (g.f-64)
  mode : t.getReg .x7 = (if w (g.f-64) = t.getReg .x6 then 2 else 1)
  used : read t (g.f+52) = g.d+4*(survivors ys).length
  output : TopBatch.Output t g.d (survivors ys)
  size : ys.length ≤ g.cap
  endEq : read t (g.f+4) = g.a+32*(n+c.blocks)
  cycles : c.cycles = c.steps+147*c.blocks
  calls : c.calls = c.blocks

structure Post (im : Image) (b : Word) (g : Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) (t : MachineState) (ys : Items) (c : ExecCost) : Prop
    extends Result b g n t ys c where
  regs : RegsPreserved changed s t
  frame : Keep g s t
  blocks : c.blocks ≤ g.cap-xs.length
  bound : c.steps ≤ price g fuel c.blocks
  trace : History im b g p m n s xs t ys c

def Travel (im : Image) (b : Word) (g : Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) : Prop :=
  ∃ ideal : OracleComp HashSpec Items,
    SimRun im s ideal (price g fuel (g.cap-xs.length)) (Post im b g p m n fuel s xs)

theorem finish (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : Ready g s xs) (fields : Fields g p m n s) (fuel : Nat) :
    Travel im b g p m n fuel s xs := by
  obtain ⟨t,run,le,done,_,frame⟩ := TopBatch.Next.finish code.batch v pc
  refine ⟨_,(SimRun.of_steps_val xs run).conseq (by unfold price; omega) ?_⟩
  rintro t2 ys2 c2 ⟨ht,hy,hc⟩ _
  subst t2 ys2 c2
  have x6 := done.regs .x6 (by decide)
  have keep : RegsPreserved changed s t :=
    fun q ne => done.regs q (fun e => ne
      ((by decide : ∀ r ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],r ∈ changed) _ e))
  refine ⟨⟨by rw [done.pc,x6,TopBatch.combinePC],done.cursor,
    by rw [done.mode,v.ctl.mode,x6],done.used,done.data,v.size,?_,rfl,rfl⟩,
    keep,ordinary frame,Nat.zero_le _,?_,.finish pc v fields run done⟩
  · have := g.frame.2.1
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans fields.endEq
  · change filterCost s g.f xs ≤ price g fuel 0
    unfold price
    omega

theorem advance (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k u) (le : k ≤ 7*g.r+16) (action : Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s u) (frame : Keep g s u)
    (cont : Travel im b g p m n fuel u ys) : Travel im b g p m n (fuel+1) s xs := by
  obtain ⟨ideal,sim⟩ := cont
  have size := action.extendsList.length_le
  have mono := Nat.mul_le_mul_left (7*(g.r+g.cap)+58)
    (show g.cap-ys.length ≤ g.cap-xs.length by omega)
  refine ⟨ideal,(SimRun.steps_then run sim).conseq ?_ ?_⟩
  · unfold price; rw [Nat.mul_succ]; omega
  rintro t zs _ ⟨c,out,_,rfl⟩ _
  have cy := out.cycles
  have limit := out.blocks
  have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,?_,?_,?_⟩,
    regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,?_,?_,
    .turn pc v run action out.trace⟩
  · simpa only [ExecCost.add,Nat.zero_add] using out.endEq
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; rw [out.calls]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add]
    unfold price at bound ⊢
    rw [Nat.mul_succ]; omega

#print axioms finish
#print axioms advance
end Alias29.U2752.HT3.Loop
