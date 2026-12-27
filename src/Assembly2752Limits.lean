import Assembly2752
import VerifierLimits2752
import Images2752
import Uniform2752Leaf221Glue

/-! The certificate assemblies of `Assembly2752`, `Assembly2752Honest` and
`Uniform2752Leaf221Glue` with the verifier limits supplied by
`Verifier.LayerBudget.limits_proved` instead of `verify_room` and
`verify_path`. The verifier image is fixed to `Verifier.image`; the key
generation and signing images stay arbitrary. The verifier's acceptance
correctness, `verify`, remains an input. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest VerifyStages
set_option autoImplicit false

/-- `MachineEvidence` without `verify_room` and `verify_path`, and so
without the ordinary allowance parameter. -/
structure SignEvidence (s : Submission) (Salt Body : Type) where
  fuel : ℕ
  slots : ℕ
  slots_fit : slots < 2^64
  prices : SignLoop.Plan
  registers : SignLoop.Registers
  sign_path : SignLoop.Checked s prices registers fuel slots
  sign_room : prices.cycles fuel slots < CYCLE_LIMIT
  wire : Issued.Wire s.sizes.signature Salt Body
  query : Message → Salt → Query
  accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop
  issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
    (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
    Issued.Signing s wire h sk m (query m) (accepts h m pk) fuel slots
  verify : ∀ h m pk, Issued.Verify s wire h m pk (query m) (accepts h m pk)

/-- Any `MachineEvidence` gives a `SignEvidence` by forgetting two fields. -/
def MachineEvidence.toSign {s : Submission} {Salt Body : Type} {ordinary : ℕ}
    (m : MachineEvidence s Salt Body ordinary) : SignEvidence s Salt Body :=
  ⟨m.fuel, m.slots, m.slots_fit, m.prices, m.registers, m.sign_path, m.sign_room,
    m.wire, m.query, m.accepts, m.issue, m.verify⟩

/-- `honest_of_paths` with the verifier cycles from `limits_proved`. -/
theorem honest_of_limits {A Salt Body : Type} {kg sg : Image}
    (k : KeyEvidence (submission kg sg Verifier.image) A)
    (m : SignEvidence (submission kg sg Verifier.image) Salt Body)
    (a : AverageEvidence (submission kg sg Verifier.image)) :
    (submission kg sg Verifier.image).Completeness ∧
      (submission kg sg Verifier.image).CompressionBudgets := by
  let s := submission kg sg Verifier.image
  obtain ⟨key, _keyEnd⟩ := Keygen.total_and_terminates k.path k.fits
  obtain ⟨cycles, _ceiling, _blocks, _verifyEnd⟩ := Verifier.LayerBudget.limits_proved kg sg
  have room : 502029 < CYCLE_LIMIT := by decide
  have agree := Issued.verify_sign m.wire m.query m.accepts m.issue m.verify cycles room
  have kgMoment : ∀ sk, s.budgetMoment sk .keygen BUDGET_KEYGEN ≤
      (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := fun sk =>
    ((k.path sk).budget_iff k.fits _ (k.covers sk)).mpr (k.cost sk)
  cases a.failures with
  | direct eT tail budget =>
    exact ⟨s.completeness_of_lost_key_run a.lost a.eK eT key agree a.key tail budget,
      s.compressionBudgets_iff.mpr ⟨kgMoment, fun sk =>
        (s.signMoment_le_direct sk).trans (a.model sk).direct⟩⟩
  | split small covers early =>
    exact s.honest_fields_of_average kgMoment a.model key agree a.lost a.eK small a.key covers early

/-- `certificate_of_paths` for the 2,752-byte verifier image, at the
proved bound of 502,029 verification cycles. -/
theorem certificate_of_limits {A Salt Body : Type} {kg sg : Image}
    (ks : kg.byteSize < MAX_PROGRAM_BYTES) (ss : sg.byteSize < MAX_PROGRAM_BYTES)
    (k : KeyEvidence (submission kg sg Verifier.image) A)
    (m : SignEvidence (submission kg sg Verifier.image) Salt Body)
    (a : AverageEvidence (submission kg sg Verifier.image))
    (security : (submission kg sg Verifier.image).Security) :
    Certificate (submission kg sg Verifier.image) 502029 := by
  let s := submission kg sg Verifier.image
  obtain ⟨_key, keyEnd⟩ := Keygen.total_and_terminates k.path k.fits
  obtain ⟨cycles, ceiling, blocks, verifyEnd⟩ := Verifier.LayerBudget.limits_proved kg sg
  have honest := honest_of_limits k m a
  exact ⟨(admission_iff kg sg Verifier.image).mpr ⟨ks, ss, Verifier.valid.1⟩, honest.1,
    honest.2, cycles, ceiling, blocks, security, s.termination_of_cases keyEnd
      (m.sign_path.terminates m.slots_fit m.sign_room) verifyEnd⟩

/-- `certificate_of_paths_of`: security as a consequence of Completeness. -/
theorem certificate_of_limits_of {A Salt Body : Type} {kg sg : Image}
    (ks : kg.byteSize < MAX_PROGRAM_BYTES) (ss : sg.byteSize < MAX_PROGRAM_BYTES)
    (k : KeyEvidence (submission kg sg Verifier.image) A)
    (m : SignEvidence (submission kg sg Verifier.image) Salt Body)
    (a : AverageEvidence (submission kg sg Verifier.image))
    (security : (submission kg sg Verifier.image).Completeness →
      (submission kg sg Verifier.image).Security) :
    Certificate (submission kg sg Verifier.image) 502029 :=
  certificate_of_limits ks ss k m a (security (honest_of_limits k m a).1)

/-- The concrete submission; the image size bounds come from admission. -/
theorem images2752_certificate {A Salt Body : Type}
    (k : KeyEvidence images2752 A) (m : SignEvidence images2752 Salt Body)
    (a : AverageEvidence images2752) (security : images2752.Security) :
    Certificate images2752 502029 := by
  obtain ⟨ks, ss, _⟩ := (admission_iff _ _ _).mp images2752_admission
  exact certificate_of_limits ks ss k m a security

theorem images2752_certificate_of {A Salt Body : Type}
    (k : KeyEvidence images2752 A) (m : SignEvidence images2752 Salt Body)
    (a : AverageEvidence images2752) (security : images2752.Completeness → images2752.Security) :
    Certificate images2752 502029 := by
  obtain ⟨ks, ss, _⟩ := (admission_iff _ _ _).mp images2752_admission
  exact certificate_of_limits_of ks ss k m a security

end Alias29.U2752

namespace Uniform2752.Leaf221Glue
open ShrincsGolf OracleComp OracleComp.EvalDist
set_option autoImplicit false

/-- `certificate_2752_of_leaf` on `images2752`, without the verifier limits. -/
theorem certificate_2752_of_leaf_limits {A Salt Body : Type}
    (k : Alias29.U2752.KeyEvidence Alias29.U2752.images2752 A)
    (m : Alias29.U2752.SignEvidence Alias29.U2752.images2752 Salt Body)
    (a : Alias29.U2752.AverageEvidence Alias29.U2752.images2752)
    (winProb : Adversary Alias29.U2752.images2752.sizes → Nat → ENNReal)
    (link : ∀ (adversary : Adversary Alias29.U2752.images2752.sizes) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q |
        Alias29.U2752.images2752.securityExperiment adversary] ≤ winProb adversary Q)
    (leaf : ∀ (adversary : Adversary Alias29.U2752.images2752.sizes) (Q : Nat),
      3 ≤ Q → Q - 2 ≤ 2 ^ 127 →
      winProb adversary Q ≤ ENNReal.ofReal ((Q : ℝ) * (1 / 2 ^ 127)))
    (floor : ∀ (adversary : Adversary Alias29.U2752.images2752.sizes) (Q : Nat),
      1 ≤ Q → Q < 3 →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q |
        Alias29.U2752.images2752.securityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    Certificate Alias29.U2752.images2752 502029 :=
  Alias29.U2752.images2752_certificate k m a
    (security_of_leaf Alias29.U2752.images2752 winProb link leaf floor)

end Uniform2752.Leaf221Glue
