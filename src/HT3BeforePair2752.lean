import HT3BeforeHandoff2752

/-! Both sibling batches and root selection through the saved return
address. The second batch sees the actual memory from the first. -/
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
open Keygen.RootPackets (Pair Nodes)

variable {z : Counts} {n : Nat}

def limit (z : Counts) := front z + Last.limit z.two 7183

theorem max_left (z : Counts) (h : n ≤ 7183) : Last.limit z.two n ≤ Last.limit z.two 7183 := by
  have := Nat.mul_le_mul_right z.two.cap (show 8*n+6 ≤ 8*7183+6 by omega)
  unfold Last.limit Last.rootCost
  omega

structure Exit (im : Image) (b ra : Word) (z : Counts) (s t : MachineState)
    (x : Option Pair) (c : ExecCost) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  status : t.getReg .x10 = if x.isSome then 1 else 0
  nodes : Nodes t (x.getD (0,0))
  blocks : c.blocks ≤ 14366
  calls : c.calls = c.blocks
  price : c.cycles = c.steps + 147*c.blocks
  path : ∃ u ys a d, Handoff im b ra z s u ys a ∧
    Last.Exit im b ra z.two 524288 (survivors ys).length u t x d ∧ c = a.add d

private theorem continueAt (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (s : MachineState) (ra : Word) (z : Counts) (w : MachineState × Items) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ c, Handoff im b ra z s w.1 w.2 c →
      SimRun im w.1 tree (Last.limit z.two 7183)
        (Last.Exit im b ra z.two 524288 (survivors w.2).length w.1) := by
  by_cases ok : ∃ c, Handoff im b ra z s w.1 w.2 c
  · obtain ⟨_,out⟩ := ok
    obtain ⟨h,ctx⟩ := out.inputs
    obtain ⟨tree,sim⟩ := Last.reach code ret out.pc h ctx
    exact ⟨tree,fun _ _ => sim.conseq (max_left z out.size) (fun _ _ _ post _ => post)⟩
  · exact ⟨pure none,fun c out => False.elim (ok ⟨c,out⟩)⟩

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (h : Initial s ra) (a : Incoming s z) (closed : Closed s z) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun im s tree (limit z) (Exit im b ra z s) := by
  obtain ⟨eval,sim⟩ := handoff code pc h a closed
  choose next valid using continueAt code ret s ra z
  have both := SimRun.bind (ideal₂ := next) (m₂ := Last.limit z.two 7183)
    (P₂ := fun u w _ => Last.Exit im b ra z.two 524288 (survivors w.2).length u) sim
    (by rintro _ w c ⟨rfl,out⟩ _; exact valid w c out)
  refine ⟨_,both.conseq le_rfl ?_⟩
  rintro t x _ ⟨u,w,c,d,⟨_,first⟩,_,last,_,rfl⟩ _
  have lo := first.blocks
  have hi : d.blocks ≤ 7183 := last.blocks
  refine ⟨last.pc,last.status,last.nodes,?_,?_,?_,u,w.2,c,d,first,last,rfl⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,first.calls,last.calls]
  · simp only [ExecCost.add,first.price,last.price]; omega

theorem signer (pc : s.pc = 0x5cb8) (h : Initial s 0x1010) (a : Incoming s z)
    (closed : Closed s z) : ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun Signer.image s tree (limit z) (Exit Signer.image 0x5808 0x1010 z s) :=
  reach Matched.signer TopCall.signer pc h a closed

#print axioms reach
#print axioms signer
end Alias29.U2752.HT3.Before
