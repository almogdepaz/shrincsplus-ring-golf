import Assembly2752

/-! The two honest fields of `certificate_of_paths`, Completeness and
CompressionBudgets, follow from the key, machine and average evidence
alone. Security enters only afterwards, and may be derived from
Completeness. See docs/reduction/Uniform2754WorkerThreeIssueLog.md §1. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Alias29.Contest VerifyStages
open scoped BigOperators
set_option autoImplicit false

/-- Completeness and the compression budgets, from the same evidence as
`certificate_of_paths` and without any security input. -/
theorem honest_of_paths {A Salt Body : Type} {ordinary : ℕ} {kg sg vf : Image}
    (k : KeyEvidence (submission kg sg vf) A)
    (m : MachineEvidence (submission kg sg vf) Salt Body ordinary)
    (a : AverageEvidence (submission kg sg vf)) :
    (submission kg sg vf).Completeness ∧ (submission kg sg vf).CompressionBudgets := by
  let s := submission kg sg vf
  obtain ⟨key, _keyEnd⟩ := Keygen.total_and_terminates k.path k.fits
  obtain ⟨cycles, _ceiling, _blocks, _verifyEnd⟩ := fixed_candidate_limits
    (s := s) rfl m.verify_room (fun h i => (m.verify_path h i).close)
  have room : ordinary + 293410 < CYCLE_LIMIT :=
    lt_of_le_of_lt (Nat.add_le_add_right m.verify_room _) (by decide +kernel)
  have agree := Issued.verify_sign m.wire m.query m.accepts m.issue m.verify cycles room
  have kgMoment : ∀ sk, s.budgetMoment sk .keygen BUDGET_KEYGEN ≤
      (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := fun sk =>
    ((k.path sk).budget_iff k.fits _ (k.covers sk)).mpr (k.cost sk)
  have honest : s.Completeness ∧ s.CompressionBudgets := by
    cases a.failures with
    | direct eT tail budget =>
      exact ⟨s.completeness_of_lost_key_run a.lost a.eK eT key agree a.key tail budget,
        s.compressionBudgets_iff.mpr ⟨kgMoment, fun sk =>
          (s.signMoment_le_direct sk).trans (a.model sk).direct⟩⟩
    | split small covers early =>
      exact s.honest_fields_of_average kgMoment a.model key agree a.lost a.eK small a.key covers early
  exact honest

/-- `certificate_of_paths` with security supplied as a consequence of
Completeness, which `honest_of_paths` provides. -/
theorem certificate_of_paths_of {A Salt Body : Type} {ordinary : ℕ} {kg sg vf : Image}
    (ks : kg.byteSize < MAX_PROGRAM_BYTES) (ss : sg.byteSize < MAX_PROGRAM_BYTES)
    (vs : vf.byteSize < MAX_PROGRAM_BYTES)
    (k : KeyEvidence (submission kg sg vf) A)
    (m : MachineEvidence (submission kg sg vf) Salt Body ordinary)
    (a : AverageEvidence (submission kg sg vf))
    (security : (submission kg sg vf).Completeness → (submission kg sg vf).Security) :
    Certificate (submission kg sg vf) (ordinary + 293410) :=
  certificate_of_paths ks ss vs k m a (security (honest_of_paths k m a).1)

#print axioms honest_of_paths
#print axioms certificate_of_paths_of
end Alias29.U2752
