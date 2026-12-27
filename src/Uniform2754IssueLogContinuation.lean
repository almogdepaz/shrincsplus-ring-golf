import Uniform2752MachineTransfer
import HonestOracleEagerComplement

/-! Statement and proofs.

New module: the X continuation and the completeness argument of
docs/reduction/Uniform2754WorkerThreeIssueLog.md §1, in the generic form of
`Uniform2752MachineTransfer` (win chance, continuation and event free).

* `AllAt s sk H`: every message's honest experiment succeeds on `H` (the note's `All(sk,H)`).
* `notAll_mean`: under `s.Completeness`, on a table `D` covering the every-message program, the
  table mean of `1[¬All]` is at most `FAILURE` (from `not_all_le_failure`).
* `gatedStep`: the X continuation at a raw packet table: draw `z`, install, and if `All` fails
  return `lose`, else run the continuation `cont`. `gated_mean`: if `cont h` wins with chance
  `w h` and `lose` never wins, the step wins with chance the refresh mean of `1[All]·w`, which is
  the `paid` premise of `idealEqTrial` for the reward `v = 1[All]·w`.
* `transfer_of_complete`: the analogue of `transfer_of_premises` with the All test in place of the
  tree test. It takes `complete : s.Completeness` and the cover of the every-message program in
  place of `covers`, `x`, `onMiss`, and concludes
  `Pr[win within Q] ≤ FAILURE + β · E_sk Pr[win sk | installedDraw (next sk)]`, inequality (2).
* `transfer_of_complete_gated`: the same with `v` and `next` the gated reward and the X
  continuation, so `kept` and `paid` are discharged.

Named hypotheses, all taken as given by the note itself (the same as in `transfer_of_premises`):
`eager` (the eager identity of the security experiment with the key average of the table mean
of `w`), `wle`/`wnn` (`w` is a chance), `cw` (the continuation's win chance is `w`), and the
seed `σ` with its cover `sites`. Instantiating `w`, `cont` and `eager` with the actual machine
(`InstallGame.withKey`, `InstallGame.after`, `InstallGame.eager`) needs
`Uniform2752MachineTransferGame` / `Uniform2754FinalGame21`, whose closure is outside the public
build; that step is not done here. -/

namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.CodeW (umean)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of_not probEvent_eq_ev_ind)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

private theorem umean_expect' {A : Type} [Fintype A] (f : A → ℚ) :
    umean A f = 𝔼 a, f a := by
  rw [Fintype.expect_eq_sum_div_card]
  rfl

/-- `All(sk,H)` of IssueLog §1. -/
def AllAt (s : Submission) (sk : SecretKey) (H : Hash) : Prop :=
  ∀ m : Message, (evalWithAnswerFn H (s.honest sk m)).success = true

/-- (1) of IssueLog §1 as a table mean: under completeness `1[¬All]` has mean at most `FAILURE`. -/
theorem notAll_mean (s : Submission) (complete : s.Completeness) (sk : SecretKey)
    (D : Finset Query)
    (coverAll : footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D) :
    ENNReal.ofReal (𝔼 g, if ¬ AllAt s sk (extend D ∅ g) then (1 : ℝ) else 0) ≤ FAILURE := by
  rw [← table_probability D (fun g => ¬ AllAt s sk (extend D ∅ g))]
  exact ShrincsGolf.Submission.not_all_le_failure s complete sk D coverAll

/-! ### The X continuation -/

section Gate
variable (σ : BitVec 128) (D : Finset Query) (cover : ∀ a, request σ a ∈ D)

/-- The reward of the X continuation: the chance `w` on tables passing the test, zero off it. -/
def gated (test : (↥D → BitVec 256) → Prop) (w : (↥D → BitVec 256) → ℚ) (h : ↥D → BitVec 256) : ℚ :=
  if test h then w h else 0

theorem gated_nonneg (test : (↥D → BitVec 256) → Prop) (w : (↥D → BitVec 256) → ℚ)
    (wnn : ∀ h, 0 ≤ w h) (h : ↥D → BitVec 256) : 0 ≤ gated D test w h := by
  unfold gated; split
  · exact wnn h
  · exact le_rfl

/-- The X continuation at one raw packet table: draw the refresh `z`, install, and lose unless
the installed table passes the test; otherwise run `cont` there. -/
def gatedStep {Ω : Type} (lose : Ω) (test : (↥D → BitVec 256) → Prop)
    (cont : (↥D → BitVec 256) → ProbComp Ω) (r : RawTable) : ProbComp Ω :=
  uniform (↥D → BitVec 256) >>= fun z =>
    if test (install σ D cover r z) then cont (install σ D cover r z) else pure lose

/-- The `paid` premise of `idealEqTrial` for the X continuation. -/
theorem gated_mean {Ω : Type} (lose : Ω) (win : Ω → Prop) (nl : ¬ win lose)
    (test : (↥D → BitVec 256) → Prop) (cont : (↥D → BitVec 256) → ProbComp Ω)
    (w : (↥D → BitVec 256) → ℚ) (wnn : ∀ h, 0 ≤ w h)
    (cw : ∀ h, Pr[win | cont h] = ENNReal.ofReal ((w h : ℚ) : ℝ)) (r : RawTable) :
    Pr[win | gatedStep σ D cover lose test cont r] =
      ENNReal.ofReal ((rawMean σ D cover (gated D test w) r : ℚ) : ℝ) := by
  have step (z : ↥D → BitVec 256) :
      expectedValue (if test (install σ D cover r z) then cont (install σ D cover r z)
          else (pure lose : ProbComp Ω)) (fun y => ind (win y)) =
        ENNReal.ofReal ((gated D test w (install σ D cover r z) : ℚ) : ℝ) := by
    unfold gated
    by_cases hz : test (install σ D cover r z)
    · rw [if_pos hz, if_pos hz, ← probEvent_eq_ev_ind, cw]
    · rw [if_neg hz, if_neg hz, expectedValue_pure, Rat.cast_zero, ENNReal.ofReal_zero,
        ind_of_not nl]
  rw [probEvent_eq_ev_ind, gatedStep, expectedValue_bind]
  simp only [step]
  rw [uniformMean (fun z => gated D test w (install σ D cover r z))
      (fun z => gated_nonneg D test w wnn _), umean_expect']
  rfl

end Gate

/-! ### Inequality (2) -/

/-- `transfer_of_premises` with the All test of IssueLog §1 in place of the tree test, and the
completeness argument `complete`. The fixed loss is `FAILURE = 2^-128`. -/
theorem transfer_of_complete (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (Q : ℕ) (w v : SecretKey → (↥D → BitVec 256) → ℚ)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    {Ω : Type} (next : SecretKey → RawTable → ProbComp Ω) (win : SecretKey → Ω → Prop)
    (eager : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (machinePrograms s) adv] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)))
    (complete : s.Completeness)
    (coverAll : ∀ sk, footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D)
    (wle : ∀ sk g, w sk g ≤ 1)
    (vnn : ∀ sk g, 0 ≤ v sk g)
    (kept : ∀ sk g, AllAt s sk (extend D ∅ g) → w sk g ≤ v sk g)
    (paid : ∀ sk r, Pr[win sk | next sk r] =
      ENNReal.ofReal ((rawMean (σ sk) D (sites sk) (v sk) r : ℚ) : ℝ)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[win sk | installedDraw (next sk)]) := by
  have key (sk : SecretKey) :
      ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        FAILURE + ENNReal.ofReal (biasFactor : ℝ) * Pr[win sk | installedDraw (next sk)] := by
    have hind := notAll_mean s complete sk D (coverAll sk)
    have htrial := idealEqTrial (σ sk) D (sites sk) (v sk) (vnn sk) (next sk) (win sk) (paid sk)
    have hbeta : ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) ≤
        ENNReal.ofReal (biasFactor : ℝ) * Pr[win sk | installedDraw (next sk)] := by
      rw [htrial]
      exact transferAtKey (σ sk) D (sites sk) (v sk) (vnn sk) _ le_rfl
    have hi : (0 : ℝ) ≤ 𝔼 g, if ¬ AllAt s sk (extend D ∅ g) then (1 : ℝ) else 0 :=
      expect_nonneg fun g _ => by split <;> norm_num
    have hv : (0 : ℝ) ≤ 𝔼 g, ((v sk g : ℚ) : ℝ) :=
      expect_nonneg fun g _ => Rat.cast_nonneg.mpr (vnn sk g)
    have hsplit : ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        (𝔼 g, if ¬ AllAt s sk (extend D ∅ g) then (1 : ℝ) else 0) + 𝔼 g, ((v sk g : ℚ) : ℝ) := by
      have hu : ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) = 𝔼 g, ((w sk g : ℚ) : ℝ) := by
        rw [umean_expect']
        simp only [Fintype.expect_eq_sum_div_card, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
      rw [hu, ← expect_add_distrib]
      refine expect_le_expect fun g _ => ?_
      by_cases hg : AllAt s sk (extend D ∅ g)
      · rw [if_neg (not_not.mpr hg)]
        have h1 : ((w sk g : ℚ) : ℝ) ≤ ((v sk g : ℚ) : ℝ) := by exact_mod_cast kept sk g hg
        linarith
      · rw [if_pos hg]
        have h1 : ((w sk g : ℚ) : ℝ) ≤ 1 := by exact_mod_cast wle sk g
        have h2 : (0 : ℝ) ≤ ((v sk g : ℚ) : ℝ) := Rat.cast_nonneg.mpr (vnn sk g)
        linarith
    calc ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)
        ≤ ENNReal.ofReal
            ((𝔼 g, if ¬ AllAt s sk (extend D ∅ g) then (1 : ℝ) else 0) +
              𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_le_ofReal hsplit
      _ = ENNReal.ofReal (𝔼 g, if ¬ AllAt s sk (extend D ∅ g) then (1 : ℝ) else 0) +
          ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_add hi hv
      _ ≤ _ := add_le_add hind hbeta
  rw [← machine_experiment s adv, eager]
  refine le_trans (expectedValue_mono ($ᵗ SecretKey : ProbComp SecretKey)
    (g := fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ))
    (h := fun sk => FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)]) key) (le_of_eq ?_)
  have hc : ∀ sk : SecretKey, ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)] =
      Pr[win sk | installedDraw (next sk)] * ENNReal.ofReal (biasFactor : ℝ) :=
    fun _ => mul_comm _ _
  rw [expectedValue_add, expectedValue_const (by simp [FAILURE])]
  congr 1
  simp only [hc]
  rw [expectedValue_mul_const, mul_comm]

/-- (2) with the X continuation: the reward is `1[All]·w` and the trial is `gatedStep`, so the
`kept` and `paid` premises are discharged. `cont sk h` is the run from the key on at the
installed table `h`, with win chance `w sk h`. -/
theorem transfer_of_complete_gated (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (Q : ℕ) (w : SecretKey → (↥D → BitVec 256) → ℚ)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    {Ω : Type} (lose : Ω) (win : Ω → Prop) (nl : ¬ win lose)
    (cont : SecretKey → (↥D → BitVec 256) → ProbComp Ω)
    (eager : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (machinePrograms s) adv] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)))
    (complete : s.Completeness)
    (coverAll : ∀ sk, footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D)
    (wle : ∀ sk g, w sk g ≤ 1) (wnn : ∀ sk g, 0 ≤ w sk g)
    (cw : ∀ sk h, Pr[win | cont sk h] = ENNReal.ofReal ((w sk h : ℚ) : ℝ)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[win | installedDraw
            (gatedStep (σ sk) D (sites sk) lose (fun h => AllAt s sk (extend D ∅ h)) (cont sk))]) :=
  transfer_of_complete s adv D Q w
    (fun sk => gated D (fun h => AllAt s sk (extend D ∅ h)) (w sk)) σ sites
    (fun sk => gatedStep (σ sk) D (sites sk) lose (fun h => AllAt s sk (extend D ∅ h)) (cont sk))
    (fun _ => win) eager complete coverAll wle
    (fun sk => gated_nonneg D _ (w sk) (wnn sk))
    (fun sk g hg => by simp only [gated, if_pos hg]; exact le_rfl)
    (fun sk r => gated_mean (σ sk) D (sites sk) lose win nl _ (cont sk) (w sk) (wnn sk) (cw sk) r)

#print axioms notAll_mean
#print axioms gated_mean
#print axioms transfer_of_complete
#print axioms transfer_of_complete_gated
end
end Uniform2752.Machine
