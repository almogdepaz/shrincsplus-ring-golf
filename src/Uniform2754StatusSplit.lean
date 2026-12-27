import Uniform2754StatusPath
import Alias29Sim
import EvaluatedExecuteSplit
import EvaluatedHashStep
import EvaluatedOrdinaryStep
import EvaluatedOrdinaryFailure
import EvaluatedHalt
import EvaluatedEcallFailure
import EvaluatedFetchNone
import EvaluatedExecuteZero
/-!
# Status §2.3, per-hash route: splitting clean runs, and lockstep segments

`path_split` is the `PathAll` form of `evaluated_execute_split`. If the first `a` steps are clean
and, when they stop unfinished, the remaining `b` steps from that state are clean, then all
`a + b` steps are clean.

`sim_path`: a lockstep match (`ExecSim`) makes the same queries as its ideal program, so it is
clean wherever the ideal program is clean. `clean_of_sim` turns an exact-cost `SimRun` segment
(for example the group PRF, `TreeLeaf.run_group`) into `CleanRuns`, given that its ideal program
is clean on h. This is the `PathAll` twin of `TreeLeaf.fixed_prefix`.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {h : Hash} {P : Query → Prop}

private theorem pure_path {α : Type} {p : OracleComp HashSpec α} (e : ∃ a, p = pure a) :
    PathAll h P p := by
  obtain ⟨a, rfl⟩ := e
  trivial

theorem path_split : ∀ (a : Nat) (s : MachineState) (b : Nat),
    PathAll h P (Riscv.execute im a s) →
    (∀ u, (evalWithAnswerFn h (Riscv.execute im a s)).exit = .unfinished →
      (evalWithAnswerFn h (Riscv.execute im a s)).state = u → PathAll h P (Riscv.execute im b u)) →
    PathAll h P (Riscv.execute im (a + b) s) := by
  intro a
  induction a with
  | zero =>
    intro s b _ rest
    rw [Nat.zero_add]
    apply rest s <;> rw [evaluated_execute_zero]
  | succ n ih =>
    intro s b first rest
    rw [show n + 1 + b = (n + b) + 1 by omega]
    rcases hf : fetch im s with _ | i
    · exact pure_path ⟨_, by simp [Riscv.execute, hf] <;> rfl⟩
    · rcases Classical.em (i = .base .ECALL) with hE | hE
      · subst hE
        by_cases h0 : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
        · rw [execute_hash (n + b) hf h0.1 h0.2]
          rw [execute_hash n hf h0.1 h0.2] at first
          rw [evaluated_hash_step h n hf h0.1 h0.2] at rest
          rw [pathAll_bind] at first ⊢
          refine ⟨first.1, ?_⟩
          rw [pathAll_map] at first ⊢
          have q : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
          rw [q] at first ⊢
          exact ih _ b first.2 (fun u e1 e2 => rest u e1 e2)
        · by_cases h1 : s.getReg .x5 = 1#64
          · exact pure_path ⟨_, execute_halt (n + b) hf h1⟩
          · by_cases h0' : s.getReg .x5 = 0
            · have hv : hashArgumentsValid s = false := by
                cases hvv : hashArgumentsValid s
                · rfl
                · exact absurd ⟨h0', hvv⟩ h0
              have h0'' : s.getReg .x5 = 0#64 := h0'
              have h1' : s.getReg .x5 ≠ 1#64 := by rw [h0'']; decide
              exact pure_path ⟨_, by simp [Riscv.execute, hf, h0'', hv, h1'] <;> rfl⟩
            · have h0'' : s.getReg .x5 ≠ 0#64 := h0'
              exact pure_path ⟨_, by simp [Riscv.execute, hf, h0'', h1] <;> rfl⟩
      · rcases hs : ordinaryStep s i with _ | t
        · refine pure_path ⟨{ exit := .failure, state := s, cycles := 1, compressions := 0 }, ?_⟩
          cases i with
          | base j =>
            cases j <;> first | exact absurd rfl hE | simp_all [Riscv.execute]
          | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
          | sraiw rd rs sh => simp [Riscv.execute, hf, hs]
        · rw [execute_ordinary (n + b) hf hs, pathAll_map]
          rw [execute_ordinary n hf hs, pathAll_map] at first
          rw [evaluated_ordinary_step h n hf hs] at rest
          exact ih t b first (fun u e1 e2 => rest u e1 e2)

/-- A lockstep match makes the queries of its ideal program, in order. -/
theorem sim_path {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (hp : PathAll h P ideal) : PathAll h P exec := by
  induction sim with
  | pure _ => trivial
  | @query_bind _ q _ _ _ ih =>
    change P q ∧ PathAll h P _ at hp
    exact ⟨hp.1, ih (h q) hp.2⟩

/-- The `PathAll` twin of `TreeLeaf.fixed_prefix`. -/
theorem clean_of_sim {α : Type} {s : MachineState} {ideal : OracleComp HashSpec α} {cost : ExecCost}
    {Post : MachineState → α → Prop}
    (run : SimRun im s ideal cost.steps (fun t a k => Post t a ∧ k = cost))
    (hp : PathAll h P ideal) :
    ∃ t, CleanRuns im h P s t cost.steps ∧
      (∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+cost.steps) s) =
        (evalWithAnswerFn h (Riscv.execute im fuel t)).charge cost.cycles cost.blocks) ∧
      Post t (evalWithAnswerFn h ideal) := by
  have cut : ExecSim (fun e a _ _ => ∃ t, e = ⟨.unfinished,t,cost.cycles,cost.blocks⟩ ∧ Post t a)
      (Riscv.execute im cost.steps s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run cost.steps le_rfl pure
    rintro t a k ⟨⟨post,rfl⟩,-⟩ -
    rw [Nat.sub_self,Riscv.execute]
    exact .pure ⟨t,rfl,post⟩
  obtain ⟨t, eq, post⟩ := cut.eval h
  refine ⟨t, ?_, ?_, post⟩
  · intro fuel more
    rw [Nat.add_comm]
    apply path_split _ s fuel (sim_path cut hp)
    intro u _ e2
    rw [eq] at e2
    subst e2
    exact more
  · intro fuel
    rw [Nat.add_comm, evaluated_execute_split, eq]
    rfl

#print axioms path_split
#print axioms sim_path
#print axioms clean_of_sim

end Uniform2754.StatusPath
