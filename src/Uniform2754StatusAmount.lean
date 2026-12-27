import Uniform2754StatusClasses
import Uniform2752AdjustedFee
import Uniform2754TransportBottomDriverOuterMeterRecord
import Uniform2754TransportBottomDriverOuterMeterStamp
import Uniform2752FinalPOuterDecoderP
/-!
# Status §§3.2, 5 and 6.2 on the actual dispatch

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`. The amount of (5) at the class
law, the kept trial `x.trial G r h (x.keptRecord G r h (adjustedRetained … valid))` of §5.2,
and `comparison_of_status` with every input discharged except:

* `hchunk` — (6) of §3.2, `chunk x.status Rₑ b = Sₖ` at every fibre table i
  (from `v.seen = Bₑ` for the adapter networks);
* `valid` — §5.2, with Issue log §3 for the `floor`/`low` fields;
* `htab` — §5.1, the tabulated `r, h` draws equal the rational law `rh`.
-/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures strong usable)

namespace Outer
namespace Joint
namespace Services
namespace StatusClasses
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP normal_decoderP rare_decoderP)

/-! ## The kept record bills exactly its class (Status §5.2, §6.1) -/

/-- The `SignalEvents` branch of `keptRecord` on one class, as a term. -/
theorem keptEvents {Q : ℕ} (D : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
    (a : D.Retained g r h) (R : Table) (k : Mask) :
    SignalEvents ((D.select R k).observed Q g r h) ((D.select R k).cells g r h) Q a.sk a.oracle
      (chunk D.status R k) (D.keptReward g r h a) a.fee (D.tag g r h) := by
  have cmp := a.compare R k
  have un := D.uniform R k
  dsimp only at cmp un ⊢
  generalize chunk D.status R k = S at cmp un ⊢
  have hit (U) (z : ℚ) (nz : 0 ≤ z) (p : z < D.keptReward g r h a U) :
      z < 1 ∧ D.wins a.sk a.oracle U ∧ a.keep U := by
    unfold Dispatch.keptReward flag at p
    split at p
    · exact ⟨p,by assumption⟩
    exact (not_lt_of_ge nz p).elim
  refine ⟨fun U _ => a.nn U,?_,?_,?_⟩
  · intro U hU p
    have win := (hit U 0 le_rfl p).2
    have same : D.keptReward g r h a U = D.reward a.sk a.oracle U := by
      unfold Dispatch.keptReward Dispatch.reward flag
      rw [if_pos win,if_pos win.1]
    rw [same] at p ⊢
    exact D.positive g r h a.sk a.oracle R k U (un U hU) (a.valid U win) p
  · intro T t d W w cp n p
    obtain ⟨lo,b⟩ := hit W _ (a.nn T d) p
    exact (cmp T t d W w cp n lo b).1
  intro T t d W w cp n p
  obtain ⟨lo,b⟩ := hit W _ (a.nn T d) p
  exact (cmp T t d W w cp n lo b).2

theorem classMean_congr (S : Finset Table) {f g : Table → ℚ} (h : ∀ T ∈ S, f T = g T) :
    classMean S f = classMean S g := by
  unfold classMean
  rw [sum_congr rfl h]

theorem ev_le_one {ι : Type} [Fintype ι] (μ : Law ι) {f : ι → ℚ} (h : ∀ i, f i ≤ 1) :
    μ.ev f ≤ 1 := by
  have := ev_le μ h
  have e : μ.ev (fun _ => (1 : ℚ)) = 1 := by
    unfold Law.ev
    simp only [mul_one]
    exact μ.unit
  linarith

theorem classMean_le_one (S : Finset Table) (hS : S.Nonempty) {f : Table → ℚ}
    (h : ∀ T ∈ S, f T ≤ 1) : classMean S f ≤ 1 := by
  unfold classMean
  have hc : (0 : ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  rw [div_le_one hc]
  have := sum_le_sum h
  simpa using this

theorem flag_le_one (p : Prop) : flag p ≤ 1 := by
  unfold flag
  split <;> norm_num

/-! ## The actual data at every key -/

variable {K ι X : Type} [Fintype ι] [Fintype X] (Q : ℕ)
    (li : K → Law ι) (S : K → Finset Table) (rh : Law X) (pt : X → Starts × DigTab)
    (P : _root_.Alias29.U2754.DigestP.Point) (fail : K → Failures)
    (u : K → Wide.Scan2754P.Input P) (g0 : DigGame)
    (D : K → ι → Dispatch Q)
    (sk : K → ι → Starts → DigTab → SecretKey)
    (oracle : K → ι → Starts → DigTab → Table → Hash)
    (All : K → ι → Starts → DigTab → Table → Prop)

/-- `keep U ↔ U ∈ Sₖ ∧ All(sk, oracle U)` (§5.2). -/
def keepAt (k : K) (i : ι) (r : Starts) (H : DigTab) (U : Table) : Prop :=
  U ∈ S k ∧ All k i r H U

/-- The validity input of §5.2. -/
def ValidInput : Prop :=
  ∀ k i r H U, (D k i).wins (sk k i r H) (oracle k i r H) U ∧ keepAt S All k i r H U →
    ((D k i).applyAt U).Valid (sk k i r H) (oracle k i r H) U

/-- The kept trial at `k,i,r,h`: `x.trial G r h (x.keptRecord G r h a)` with
`a = adjustedRetained … valid`. -/
def keptTrial (valid : ValidInput Q S D sk oracle All) (k : K) (i : ι) (r : Starts) (H : DigTab) :
    Trial Q (D k i).applyAt (keyGame P fail u g0 k) r H :=
  (D k i).trial (keyGame P fail u g0 k) r H ((D k i).keptRecord (keyGame P fail u g0 k) r H
    ((D k i).adjustedRetained (keyGame P fail u g0 k) r H (sk k i r H) (oracle k i r H)
      (keepAt S All k i r H) (valid k i r H)))

/-- Status (5), on the class law: the mean over `T ∈ Sₖ` and the draws of
`All ∧ Win` at the reconstructed oracle. -/
def statusAmount (k : K) : ℝ≥0∞ :=
  ENNReal.ofReal ((li k).ev fun i => classMean (S k) fun T =>
    rh.ev fun z => flag (All k i (pt z).1 (pt z).2 T ∧
      (D k i).wins (sk k i (pt z).1 (pt z).2) (oracle k i (pt z).1 (pt z).2) T) : ℝ)

/-- The engine at a table: the network's machine. -/
def engineAt (k : K) (i : ι) (T : Table) : Engine := ((D k i).applyAt T).machine (Q-2) T

/-- Status (10): the amount is the kept mean. -/
theorem kept_eq (valid : ValidInput Q S D sk oracle All) (k : K) :
    statusAmount Q li S rh pt D sk oracle All k = ENNReal.ofReal
      (keptMean Q li S rh pt (fun k i => (D k i).applyAt) (keyGame P fail u g0)
        (keptTrial Q S P fail u g0 D sk oracle All valid) k : ℝ) := by
  unfold statusAmount keptMean
  congr 3
  funext i
  refine classMean_congr _ fun T hT => ?_
  congr 1
  funext z
  show _ = flag (_ ∧ _)
  unfold keepAt
  congr 1
  apply propext
  constructor
  · rintro ⟨a, w⟩; exact ⟨w, hT, a⟩
  · rintro ⟨w, _, a⟩; exact ⟨a, w⟩

theorem amount_le_one (hS : ∀ k, (S k).Nonempty) (k : K) :
    statusAmount Q li S rh pt D sk oracle All k ≤ 1 := by
  unfold statusAmount
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((li k).ev fun i => classMean (S k) fun T =>
    rh.ev fun z => flag (All k i (pt z).1 (pt z).2 T ∧
      (D k i).wins (sk k i (pt z).1 (pt z).2) (oracle k i (pt z).1 (pt z).2) T)) ≤ 1 :=
    ev_le_one _ fun i => classMean_le_one _ (hS k) fun T _ => ev_le_one _ fun z => flag_le_one _
  exact_mod_cast this

theorem keyGame_quiet (hu : ∀ k, (u k).oth = pure false) (k : K) (hk : usable (fail k)) :
    (keyGame P fail u g0 k).oth = pure false := by
  unfold keyGame
  by_cases h : strong (fail k)
  · rw [dif_pos h]; exact hu k
  · rw [dif_neg h, dif_pos hk]; exact hu k

theorem keyGame_law (k : K) (hk : usable (fail k)) :
    𝒮[accDist (config (keyGame P fail u g0 k))] = 𝒮[decodeLaw (decoderP P (u k) (fail k))] := by
  by_cases h : strong (fail k)
  · have hg : keyGame P fail u g0 k = (Strong2754P.postedMasked P (u k) (fail k) h).game :=
      dif_pos h
    rw [hg]
    exact normal_decoderP P (u k) (fail k) h
  · have hg : keyGame P fail u g0 k = Wide.Scan2754P.game P (Wide.data hk) (u k) := by
      unfold keyGame
      rw [dif_neg h, dif_pos hk]
    rw [hg]
    exact rare_decoderP P (u k) (fail k) h hk

/-- Status §§3.1–6.3 on the actual dispatch: `Comparison` with the amount (5). -/
theorem comparison_of_dispatch (hS : ∀ k, (S k).Nonempty)
    -- §3.2 (6): one class before drawing i, r, h
    (R : K → Table) (b : K → Mask) (hchunk : ∀ k i, chunk (D k i).status (R k) (b k) = S k)
    -- §5.2 with Issue log §3: validity of kept winning tables
    (valid : ValidInput Q S D sk oracle All)
    -- §5.1: the input uₖ takes `pure false` for the other experiment
    (hu : ∀ k, (u k).oth = pure false)
    -- §5.1: the tabulated draws of `reader_bound` are the rational law `rh`
    (htab : ∀ k, usable (fail k) → ∀ (f : Starts → DigTab → ℚ), (∀ r H, 0 ≤ f r H) →
      (expectedValue (tab (fun (_ : Message) => (config (keyGame P fail u g0 k)).r0Dist)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => decodeLaw (decoderP P (u k) (fail k))))
          fun H => ENNReal.ofReal (f r H : ℝ)) =
      ENNReal.ofReal (rh.ev (fun z => f (pt z).1 (pt z).2) : ℝ)) :
    Strong2754P.Comparison P fail (coinLaw Q li S hS) (fun k _ => u k) (coinAdv Q (engineAt Q D))
      (fun _ _ => 0) Q (statusAmount Q li S rh pt D sk oracle All)
      (Strong2754P.residualGap fail (sideMean Q li S rh pt (fun k i => (D k i).applyAt)
        (keyGame P fail u g0) (keptTrial Q S P fail u g0 D sk oracle All valid))) := by
  refine comparison_of_status Q li S rh pt (fun k i => (D k i).applyAt) P fail u g0
    (keptTrial Q S P fail u g0 D sk oracle All valid) hS (engineAt Q D)
    (statusAmount Q li S rh pt D sk oracle All) R b
    (fun k i => (D k i).select (R k) (b k)) ?_ ?_ ?_
    (fun k => decodeLaw (decoderP P (u k) (fail k))) htab
    (fun k hk => keyGame_quiet P fail u g0 hu k hk) (fun k hk => keyGame_law P fail u g0 k hk) ?_ ?_
    (fun k _ => kept_eq Q li S rh pt P fail u g0 D sk oracle All valid k)
    (fun k _ => amount_le_one Q li S rh pt D sk oracle All hS k)
  · intro k _ i
    have e := (D k i).uniform (R k) (b k)
    rw [hchunk k i] at e
    exact e
  · intro k _ i r H
    have e := (D k i).exact_mask (keyGame P fail u g0 k) r H (R k) (b k)
    dsimp only at e
    rw [hchunk k i] at e
    exact e
  · intro k _ i r H
    have e := keptEvents (D k i) (keyGame P fail u g0 k) r H
      ((D k i).adjustedRetained (keyGame P fail u g0 k) r H (sk k i r H) (oracle k i r H)
        (keepAt S All k i r H) (valid k i r H)) (R k) (b k)
    rw [hchunk k i] at e
    exact e
  · intro k _ L hL i T _
    exact ((D k i).applyAt T).capped Q T L hL
  · intro k _ L hL i T _ r H
    exact ((D k i).applyAt T).payable Q (keyGame P fail u g0 k) r H _ T L hL
      (fun d => ((D k i).applyAt T).tagged Q (keyGame P fail u g0 k) r H T d L hL)

#print axioms keptEvents
#print axioms kept_eq
#print axioms amount_le_one
#print axioms keyGame_law
#print axioms comparison_of_dispatch

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
