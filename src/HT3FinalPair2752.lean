import HT3FinalWalk2752
import HT3FinalRoot2752
import HT3RootKeygen2752

/-! Return the actual pair on each final child branch. The ideal
computation obtains the pair by looking up the first equal labels
in the resulting lists and reading the two selected values. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items prepared survivors)
open TopCombine (loc First NoRows)
open Keygen.RootPackets (Pair Nodes)
open Loop (Layout)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

variable {im : Image} {b ra : Word} {s t : MachineState} {g : Loop.Layout}
variable {m n l d : Nat} {ys : Items} {c : ExecCost} {x : Option Pair}

def Pick (s : MachineState) (l n : Nat) (x : Option Pair) :=
  (NoRows (prepared s) l n ∧ x = none) ∨
  ∃ i j, First (prepared s) l n i j ∧ x = some (TopCall.pair (Root.chosen s i j))

theorem pick (s : MachineState) (l n : Nat) : ∃ x, Pick s l n x := by
  rcases TopCombine.choose (prepared s) l n with none|⟨i,j,first⟩
  · exact ⟨_,.inl ⟨none,rfl⟩⟩
  · exact ⟨_,.inr ⟨i,j,first,rfl⟩⟩

def rootCost (cap n : Nat) := (8*n+6)*cap + 15
def limit (g : Loop.Layout) (n : Nat) := Loop.budget g g.cap + rootCost g.cap n

theorem terminal (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (h : Ready s b ra l n) (sel : Pick s l n x) :
    ∃ t k, Steps im s k k t ∧ k ≤ rootCost l n ∧
      Root.Returned s t ra (if x.isSome then 1 else 0) (x.getD (0,0)) := by
  rcases sel with ⟨none,rfl⟩|⟨i,j,hit,rfl⟩
  · obtain ⟨t,run,out⟩ := Root.miss code.batch ret h.toReady none
    exact ⟨t,_,run,by unfold Root.missCost rootCost; omega,out⟩
  · obtain ⟨t,run,out⟩ := Root.accept code.batch ret h.toReady hit (h.aligned i j hit)
    exact ⟨t,_,run,Root.success_le hit,out.toReturned⟩

structure Exit (im : Image) (b ra : Word) (g : Loop.Layout) (m n : Nat) (s t : MachineState)
    (x : Option Pair) (c : ExecCost) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  status : t.getReg .x10 = if x.isSome then 1 else 0
  nodes : Nodes t (x.getD (0,0))
  blocks : c.blocks ≤ g.cap
  calls : c.calls = c.blocks
  price : c.cycles = c.steps+147*c.blocks
  path : ∃ u ys a k, Loop.Batch im b g 0x92040 m s u ys a ∧
    Pick u (survivors ys).length n x ∧ Steps im u k k t ∧
    Root.Returned u t ra (if x.isSome then 1 else 0) (x.getD (0,0)) ∧
    c = a.add ⟨k,k,0,0⟩

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (h : Loop.Input g 0x92040 m s) (ctx : Context s g ra d n) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun im s tree (limit g n) (Exit im b ra g m n s) := by
  obtain ⟨eval,sim⟩ := batch code pc h
  choose select spec using pick
  let f : MachineState × Items → Option Pair :=
    fun a => select a.1 (survivors a.2).length n
  refine ⟨_,SimRun.then_steps_var (M := rootCost g.cap n) (SimRun.map f sim) ?_⟩
  rintro u _ a ⟨⟨v,ys⟩,⟨eq,out⟩,rfl⟩ _
  change u = v at eq
  subst v
  change Loop.Batch im b g 0x92040 m s u ys a at out
  have sel := spec u (survivors ys).length n
  obtain ⟨t,k,run,le,last⟩ := terminal code ret (ready h ctx out) sel
  have count := (TopBatch.survivors_length ys).trans out.size
  have bound := Nat.mul_le_mul_left (8*n+6) count
  have cy := out.cycles
  refine ⟨k,k,t,?_,run,last.pc,last.flag,last.limbs,?_,?_,?_,u,ys,a,k,out,sel,run,last,rfl⟩
  · unfold rootCost at le ⊢; omega
  · exact out.blocks
  · exact out.calls
  · simp only [ExecCost.add]; omega

theorem signer (pc : s.pc = 0x5cb8) (h : Loop.Input g 0x92040 m s)
    (ctx : Context s g 0x1010 d n) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun Signer.image s tree (limit g n) (Exit Signer.image 0x5808 0x1010 g m n s) :=
  reach Matched.signer TopCall.signer pc h ctx

#print axioms terminal
#print axioms reach
#print axioms signer
end Alias29.U2752.HT3.Last
