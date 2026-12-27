import HT3LaunchDown2752
import HT3LaunchInsertBound2752

/-! Split the official keygen execution at the actual seek on frame
514. The short-fuel bound needs no traversal assumption. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {sk : SecretKey} {h : Hash} {s v : MachineState} {i j budget : Nat}

/-- The exact prefix, the original frame snapshot and its third tip
all belong to the same key and fixed answer function. -/
structure TipPrefix (sk : SecretKey) (h : Hash) (s v : MachineState) (i j : Nat) : Prop where
  run : Runs .keygen h (initialState images2752 .keygen sk) v i j 380726
  steps : i ≤ 29276704
  cycles : j ≤ 87097174
  loaded : Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
    (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) s
  tip : NextTip .keygen h s v

theorem TipPrefix.atCut (p : TipPrefix sk h s v i j) :
    evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image i
      (initialState images2752 .keygen sk)) =
      { exit := .unfinished, state := v, cycles := j, compressions := 380726 } := by
  have run := p.run 0
  rw [Nat.zero_add] at run
  exact run

theorem TipPrefix.short (p : TipPrefix sk h s v i j) (fuel : Nat) (le : fuel ≤ i) :
    let e := evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
      (initialState images2752 .keygen sk))
    e.cycles ≤ j ∧ e.compressions ≤ 380726 := by
  have mono := evaluated_execute_mono Keygen.Image2752.image h fuel
    (initialState images2752 .keygen sk) (i-fuel)
  rw [Nat.add_sub_of_le le,p.atCut] at mono
  exact mono

/-- The interpreter resumes on precisely the unused fuel. -/
theorem TipPrefix.resume (p : TipPrefix sk h s v i j) (fuel : Nat) (ge : i ≤ fuel) :
    evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
      (initialState images2752 .keygen sk)) =
      (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image (fuel-i) v)).charge j 380726 := by
  have run := p.run (fuel-i)
  rw [Nat.sub_add_cancel ge] at run
  exact run

/-- Only the traversal from the reached frame-514 state and the
tail selected there are charged to the remaining budget. -/
def TipRemainder (h : Hash) (s v : MachineState) (budget : Nat) : Prop :=
  ∃ t a b k c, Runs .keygen h v t a b k ∧ Tail s t c ∧ k + c ≤ budget

theorem TipPrefix.blocks (p : TipPrefix sk h s v i j)
    (rest : TipRemainder h s v budget) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
      (initialState images2752 .keygen sk))).compressions ≤ 380726 + budget := by
  rcases le_total fuel i with le | ge
  · exact (p.short fuel le).2.trans (Nat.le_add_right _ _)
  rw [p.resume fuel ge,Execution.charge_compressions]
  apply Nat.add_le_add_left
  obtain ⟨t,a,b,k,c,path,out,price⟩ := rest
  refine (evaluated_execute_mono Mode.keygen.image h (fuel-i) v a).2.trans ?_
  rw [path (fuel-i),Execution.charge_compressions]
  exact (Nat.add_le_add_left (out.bound p.loaded (fuel-i)) k).trans price

/-- Choose the reachable state first. Its prefix price and all
shorter prices hold even without a proof of the remaining traversal. -/
theorem keygen_next_tip_blocks (sk : SecretKey) (h : Hash) :
    ∃ s v i j, TipPrefix sk h s v i j ∧
      (∀ fuel ≤ i, (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
        (initialState images2752 .keygen sk))).compressions ≤ 380726) ∧
      ∀ budget, TipRemainder h s v budget → ∀ fuel,
        (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
          (initialState images2752 .keygen sk))).compressions ≤ 380726 + budget := by
  obtain ⟨s,v,i,j,run,steps,cycles,loaded,tip⟩ := keygen_next_tip sk h
  have p : TipPrefix sk h s v i j := ⟨run,steps,cycles,loaded,tip⟩
  exact ⟨s,v,i,j,p,fun fuel le => (p.short fuel le).2,fun _ rest => p.blocks rest⟩

#print axioms TipPrefix.atCut
#print axioms TipPrefix.short
#print axioms TipPrefix.resume
#print axioms TipPrefix.blocks
#print axioms keygen_next_tip_blocks
end Alias29.U2752.HT3.Launch
