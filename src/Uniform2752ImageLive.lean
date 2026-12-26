import Uniform2752ImageAbstract
import Uniform2752SignLive

/-!
# `LiveImage`: the signer-image interface without counter registers

Statement. `LiveImage sub sk m lost mark visit fuel slots` is `CandidateImage` (unchanged, in
`Uniform2752ImageAbstract`) with its machine part (A) restated over the counter-free
`LiveMachine` of `Uniform2752SignLive`; the reads part (B) and key part (C) are the same fields
with the same types.

* A: `plan`, `fuel_pos`, `slots_pos`, `slots_fits`, `fuel_len`, `room`, and `machine`: for every
  hash outside the key event, a `LiveMachine` for `sub.image .sign` with step
  `visitAt (job mark visit) m (start (h seed)) fuel h`, issued queries `issuedOf …` and start
  history `[]` from `initialState sub .sign (sk, m)`.
* B, C: `baseQ`, `footQ`, `okQ`, `fail_reads`, `ok_reads`, `window`, `key_sep`, `key_in_base`,
  copied from `CandidateImage`.

Proved from the fields, as for `CandidateImage`:
* `cost_of_live`: outside the key event the sign run has at most `plan.blocks.total fuel slots`
  compressions and `plan.cycles fuel slots` cycles;
* `joint_cover_of_live`: outside the key event, no output implies the seeded loop gives up;
* `run_failure_le_of_live`: with a `Signing` frame at `2^25`, `26`, the joint failure
  probability is at most `2^-395` (as `run_failure_le_of_image`);
* `calls_of_live`: from the first live state, the machine trace is `Asked.calls` of the seeded
  loop (as `calls_of_image`);
* `runReach_of_live`, `outside_of_live`, `key_of_live`, `family_of_live`: the reads results, by
  the same proofs as for `CandidateImage`.

What is tied to an image: nothing; the 2,752 signer has to supply the fields.
-/

namespace Uniform2752.GiveUp.ImageLive
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Uniform2752.GiveUp.ImageAbstract (liftSet mem_liftSet)
open Alias29.U2752.SignLoop.Live (LiveMachine)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

structure LiveImage {Out : Type} (sub : Submission) (sk : SecretKey) (m : Message)
    (lost : OracleComp HashSpec Bool) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (fuel slots : ℕ) where
  -- A. Machine side, without counter registers.
  plan : Alias29.U2752.SignLoop.Plan
  fuel_pos : 0 < fuel
  slots_pos : 0 < slots
  slots_fits : slots < 2^64
  fuel_len : fuel ≤ 2^64
  room : plan.cycles fuel slots < CYCLE_LIMIT
  machine : ∀ h : Hash, evalWithAnswerFn h lost = false →
    LiveMachine (sub.image .sign) h plan fuel slots
      (Uniform2752.Loop.visitAt (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h)
      (fun n _ fs => Uniform2752.Loop.issuedOf (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h n fs)
      [] (initialState sub .sign (sk,m))
  -- B. Reads of the visit (as in `CandidateImage`).
  baseQ : Set Query
  footQ : Digest.Place → Stage → Set Query
  okQ : Digest.Place → Set Query
  fail_reads : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (st : Stage)
    (q : Query), evalWithAnswerFn h (visit salt a p) = Sum.inl st →
    q ∈ Uniform2752.Asked.calls h (visit salt a p) →
    q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m))) → q ∈ footQ p st
  ok_reads : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (b : Out)
    (q : Query), evalWithAnswerFn h (visit salt a p) = Sum.inr b →
    q ∈ Uniform2752.Asked.calls h (visit salt a p) →
    q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m))) → q ∈ okQ p
  window : ∀ h : Hash, evalWithAnswerFn h lost = false → ∀ n < fuel,
    ∀ (a : BitVec 256) (p : Digest.Place),
    ∀ q ∈ footprint (liftM (visit (nonce (SaltWire.start
        (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel n) a p) :
        OracleComp World (Stage ⊕ Out)),
      q ∈ Set.range (SaltWire.message (initialState sub .sign (sk,m))) →
      ∃ j : ℕ, j < fuel - n ∧ q = SaltWire.message (initialState sub .sign (sk,m))
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m)))) + (j : Salt))
  -- C. The key event.
  key_sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m)))
  key_in_base : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∈ baseQ

variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {fuel slots : ℕ}

theorem cost_of_live (I : LiveImage sub sk m lost mark visit fuel slots) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) :
    (evalWithAnswerFn h (sub.run .sign (sk,m))).compressions ≤ I.plan.blocks.total fuel slots ∧
      (evalWithAnswerFn h (sub.run .sign (sk,m))).cycles ≤ I.plan.cycles fuel slots :=
  (I.machine h hl).cost

theorem joint_cover_of_live (I : LiveImage sub sk m lost mark visit fuel slots) :
    ∀ h : Hash, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
        fuel slots h = true := by
  intro h hl failed
  exact ((I.machine h hl).loop_iff I.room).mp failed

private theorem frame_tail {w : ENNReal} (hw : w ≤ 1) :
    w * ENNReal.ofReal (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤
      (1 : ENNReal) / 2^395 := by
  have h : (RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤
      ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
  refine (mul_le_of_le_one_left' hw).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

theorem run_failure_le_of_live
    (I : LiveImage sub sk m lost mark visit (2^25) 26)
    (frame : Uniform2752.RetryPrefix.Signing sub sk m lost (job mark visit) (2^25) 26)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  (frame.joint (initial_inputs sub sk m key addr valid small).message (by decide)
    (joint_cover_of_live I)).trans (frame_tail probEvent_le_one)

theorem calls_of_live (I : LiveImage sub sk m lost mark visit fuel slots) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) {u : MachineState}
    (hu : (I.machine h hl).live fuel slots [] u) :
    ∃ tr, Alias29.U2752.SignLoop.Counter.TEnd (sub.image .sign) h
        (exhausted (Uniform2752.Loop.visitAt (job mark visit) m
          (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel h)
          fuel slots [] (fun _ => ())) u tr ∧
      tr = Uniform2752.Asked.calls h (Uniform2752.Loop.loop (job mark visit) m
        (SaltWire.start (h (SaltWire.seed (initialState sub .sign (sk,m))))) fuel slots fuel 0 []) :=
  (I.machine h hl).calls hu

/-! ### Reads and key (same proofs as for `CandidateImage`) -/

def LiveImage.fullQ (I : LiveImage sub sk m lost mark visit fuel slots)
    (p : Digest.Place) : Set Query :=
  {q | (∃ st, q ∈ I.footQ p st) ∨ q ∈ I.okQ p}

def runReach_of_live (I : LiveImage sub sk m lost mark visit fuel slots)
    (D : Finset Query) :
    RunReach (D := D) (initialState sub .sign (sk,m)) visit where
  base := liftSet D I.baseQ
  foot := fun p st => liftSet D (I.footQ p st)
  full := fun p => liftSet D (I.fullQ p)
  outside_fail := by
    intro h salt a p st q hev hq hnm hqD
    exact (mem_liftSet hqD).mpr (I.fail_reads h salt a p st q hev hq hnm)
  outside_full := by
    intro h salt a p q hq hnm hqD
    refine (mem_liftSet hqD).mpr ?_
    rcases hv : evalWithAnswerFn h (visit salt a p) with st | b
    · exact Or.inl ⟨st, I.fail_reads h salt a p st q hv hq hnm⟩
    · exact Or.inr (I.ok_reads h salt a p b q hv hq hnm)

theorem outside_of_live (I : LiveImage sub sk m lost mark visit fuel slots)
    (D : Finset Query) :
    ∃ R : RunReach (D := D) (initialState sub .sign (sk,m)) visit,
      R.base = liftSet D I.baseQ ∧ (∀ p st, R.foot p st = liftSet D (I.footQ p st)) ∧
      (∀ p, R.full p = liftSet D (I.fullQ p)) :=
  ⟨runReach_of_live I D, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem key_of_live (I : LiveImage sub sk m lost mark visit fuel slots)
    (D : Finset Query) :
    (∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (SaltWire.message (initialState sub .sign (sk,m)))) ∧
    (∀ q ∈ footprint (liftM lost : OracleComp World Bool), ∀ hq : q ∈ D,
      (⟨q, hq⟩ : D) ∈ (runReach_of_live I D).base) :=
  ⟨I.key_sep, fun q hq hqD => (mem_liftSet hqD).mpr (I.key_in_base q hq)⟩

theorem family_of_live (I : LiveImage sub sk m lost mark visit fuel slots) {h : Hash}
    (hl : evalWithAnswerFn h lost = false) :
    Uniform2752.Loop.VisitReads (job mark visit) (initialState sub .sign (sk,m)) fuel h := by
  intro n hn a p q hq mem
  obtain ⟨j, hj, e⟩ := I.window h hl n hn a p q hq mem
  refine ⟨j, hj, ?_⟩
  rw [e]
  unfold SaltWire.index
  exact (SaltWire.stream_index I.fuel_len (initialState sub .sign (sk,m))
    (h (SaltWire.seed (initialState sub .sign (sk,m)))) ⟨j, by omega⟩).symm

#print axioms cost_of_live
#print axioms joint_cover_of_live
#print axioms run_failure_le_of_live
#print axioms calls_of_live
#print axioms runReach_of_live
#print axioms outside_of_live
#print axioms key_of_live
#print axioms family_of_live
end
end Uniform2752.GiveUp.ImageLive
