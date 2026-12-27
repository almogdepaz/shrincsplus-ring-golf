import Uniform2752FinalPAveraged
import Uniform2752FinalPPrice
import Uniform2752FinalPWitness
import Alias29Masks
/-!
# From a Comparison to the literal short and weak bills, and the disjoint acceptance ranges

Docs: `docs/reduction/Uniform2754WorkerThreeMaskCosts.md` §4 (refereed) and §2.

* `Law.exists_support_max`: a finite law has a support point whose value bounds the mean.
* `weak_of_comparison` (§4.1): from **any** `Comparison P fail coin v adv n Q amount gap`,
  with `Q-2 ≤ 2^127` and `n k i ≤ 2^41` at support coins, the existential weak premise of the
  Comparison/Records tops (`*_mask`, `*_avg`) on `amount - gap`. One row `w`, depending only on
  `q = Q-2` (as in `weakScheduleLP`: `Sm.w` for `q ≤ 2^48`, else `tightCovered`), is used for
  every coin; each common-row quote is at most `cost P (data h) q w` by `fixedCost` with
  `short`/`reg`; the rare cost is averaged and bounded by its value at a maximizing support coin
  `j`, which is `weakBill P h q w (v k j).t (n k j)`.
* `short_of_comparison` (§4.2): for strong keys with `Q-2 < 380688`, lifetime `L = Q-2`
  (permitted) and row `Sm.w`; `postedShortRaw` bounds each coin's quote by
  `shortBill d (Q-2) u_i.key` with `u_i = postedMasked P (v k i) (fail k) h`; maximize over the
  support. Takes `F : ShortWeak P d B` (only its `hd` is used by `postedShortRaw`); at
  point2752, `shortWeak_interval ends_5713 point2752 point2752_inScan : ShortWeak point2752 6 …`.
* `acceptance_disjoint` (§2): if `P.K = 5713` and `29·2787157849860 ≤ M` then
  `Signing.acceptance (K = 4379) < acceptance P · M / (29 Z)`; `acceptance_disjoint_live`
  feeds it `Alias29.usable` (the usable mass bound on `live`). So no old-book scene (whose acc
  projection is at most `A(4379)`) equals a P game at a usable key.

Named inputs: `cmp`, `hi`, `hn` (weak); `cmp`, `F` (short); `hK`, `hM` (disjointness).
Not claimed: that `comparison_of_records` is refuted as a Lean statement (only the numeric
inequality behind it); the pass-probability identity (1) of §2.
-/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval

theorem Law.exists_support_max {ι : Type} [Fintype ι] (μ : Law ι) (g : ι → ℚ) :
    ∃ j, 0 < μ.wt j ∧ μ.ev g ≤ g j := by
  let s := univ.filter (fun i => 0 < μ.wt i)
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have z : ∀ i, μ.wt i ≤ 0 := fun i => by
      by_contra hi
      have : i ∈ s := by simp only [s, mem_filter, mem_univ, true_and]; linarith
      rw [h] at this; exact absurd this (Finset.notMem_empty i)
    have := Finset.sum_nonpos (s := univ) (fun i _ => z i)
    rw [μ.unit] at this; norm_num at this
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image g hs
  refine ⟨j, by simpa [s] using hj, ?_⟩
  calc μ.ev g = ∑ i, μ.wt i * g i := rfl
    _ ≤ ∑ i, μ.wt i * g j := sum_le_sum fun i _ => by
        rcases (μ.pos i).lt_or_eq with h | h
        · exact mul_le_mul_of_nonneg_left (hmax i (by simp [s, h])) (μ.pos i)
        · rw [← h]; simp
    _ = g j := by rw [← sum_mul, μ.unit, one_mul]

theorem Law.ev_mono {ι : Type} [Fintype ι] (μ : Law ι) {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) :
    μ.ev f ≤ μ.ev g := by
  simpa only [zero_add, one_mul] using μ.affine f g 0 1 (fun i => by simpa using h i)

variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞)

/-- §4.1: the literal existential weak bill from any Comparison. -/
theorem weak_of_comparison (cmp : Comparison P fail coin v adv n Q amount gap)
    (hi : Q-2 ≤ 2^127) (hn : ∀ k i, 0 < (coin k).wt i → n k i ≤ 2^41) :
    ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      ∃ w t m, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ m ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill P h (Q-2) w t m:ℝ) := by
  intro k hs h
  obtain ⟨w,small,large,size⟩ : ∃ w : Row, (Q-2 ≤ 2^48 → w.cap = 8) ∧
      (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2 ∧ Q-2 ≤ w.hi) ∧ 2^40+w.cap ≤ Weak.Nmax := by
    by_cases b : Q-2 ≤ 2^48
    · exact ⟨Sm.w, fun _ => rfl, fun _ => by omega, by decide +kernel⟩
    obtain ⟨z,hz,l,r⟩ := tightCovered (Q-2) (by omega) hi
    have := (PrefixMean.numeric z hz).1
    exact ⟨z,fun _ => by omega,fun _ => ⟨hz,l,r⟩,by unfold Weak.Nmax;omega⟩
  have hq : ∀ i, quote (Q-2) (Wide.Scan2754P.game P (Wide.data h) (v k i)) (adv k i) (2^40) w ≤
      Wide.Scan2754P.cost P (Wide.data h) (Q-2) w := by
    intro i
    refine Wide.Scan2754P.fixedCost P (Wide.data h) (v k i) (adv k i) (Q-2) w ?_
    by_cases b : Q-2 ≤ 2^48
    · rw [Final2754.earlyCharge,if_pos b]
      exact Wide.Scan2754P.short P _ _ _ _ _ (small b) b
    · obtain ⟨hw,_,up⟩ := large (by omega)
      exact Wide.Scan2754P.reg P _ _ _ _ _ hw (by omega) up
  obtain ⟨j, hj, hm⟩ := Law.exists_support_max (coin k) (fun i =>
    Wide.Scan2754P.cost P (Wide.data h) (Q-2) w + (1-(Wide.Scan2754P.tries P h (v k i).t)^(n k i)))
  refine ⟨w, (v k j).t, n k j, fun b => ⟨(large b).1, (large b).2.1⟩, size, hn k j hj, ?_⟩
  have hc : rareCost P fail coin v adv n Q k h w ≤
      Wide.Scan2754P.weakBill P h (Q-2) w (v k j).t (n k j) := by
    refine le_trans (Law.ev_mono (coin k) (fun i => add_le_add (hq i) le_rfl)) (hm.trans (le_of_eq ?_))
    unfold Wide.Scan2754P.weakBill Wide.Scan2754P.cost
    rfl
  exact (tsub_le_iff_right.mpr (cmp.rare w k hs h)).trans
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hc))

/-- §4.2: the literal existential short bill from any Comparison. -/
theorem short_of_comparison {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (cmp : Comparison P fail coin v adv n Q amount gap) :
    ∀ k, strong (fail k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill d (Q-2) u:ℝ) := by
  intro k hs hq
  have hp : Stopped.permitted (Q-2) (Q-2) := Or.inr ⟨rfl, by omega⟩
  have hb : ∀ i, quote (Q-2) (postedMasked P (v k i) (fail k) hs).game (adv k i) (Q-2) Sm.w ≤
      shortBill d (Q-2) (postedMasked P (v k i) (fail k) hs).key := fun i =>
    postedShortRaw P F (postedMasked P (v k i) (fail k) hs) (adv k i) (Q-2) (by omega)
  obtain ⟨j, _, hm⟩ := Law.exists_support_max (coin k) (fun i =>
    shortBill d (Q-2) (postedMasked P (v k i) (fail k) hs).key)
  refine ⟨(postedMasked P (v k j) (fail k) hs).key, (tsub_le_iff_right.mpr (cmp.main (Q-2) hp Sm.w k hs)).trans
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))⟩
  exact le_trans (Law.ev_mono (coin k) hb) hm

/-- §2: the old acceptance (K = 4379) is below the P acceptance (K = 5713) times any usable
mass ratio `M / (29 Z)`, `M ≥ 29 · 2787157849860`. -/
theorem acceptance_disjoint (hK : P.K = 5713) (M : ℚ) (hM : 29 * 2787157849860 ≤ M) :
    _root_.Uniform2754.Signing.acceptance <
      _root_.Uniform2754.Calls.DigestP.acceptance P * M / (29 * Alt131.Z) := by
  have hZ : (Alt131.Z : ℚ) = 2826625351680 := by
    have : Alt131.Z = 2826625351680 := by decide +kernel
    exact_mod_cast this
  set c : ℕ := 2^Alt131.RAW * Alt131.base * 255^12 * Alt131.Q2 with hc
  have e1 : _root_.Uniform2754.Signing.acceptance = (c:ℚ) * 4379 / 2^256 := by
    unfold _root_.Uniform2754.Signing.acceptance
    rw [show 2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * 4379) = c * 4379 by
      rw [hc]; ring]
    push_cast; ring
  have e2 : _root_.Uniform2754.Calls.DigestP.acceptance P = (c:ℚ) * 5713 / 2^256 := by
    unfold _root_.Uniform2754.Calls.DigestP.acceptance
    rw [hK, show 2^Alt131.RAW * Alt131.base * 255^12 * (Alt131.Q2 * 5713) = c * 5713 by
      rw [hc]; ring]
    push_cast; ring
  have cpos : (0:ℚ) < c := by
    have hb : 0 < Alt131.base := by decide +kernel
    have hq : 0 < Alt131.Q2 := by decide +kernel
    have : 0 < c := by
      rw [hc]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) hb) (by positivity)) hq
    exact_mod_cast this
  rw [e1, e2, hZ]
  have key : (4379:ℚ) < 5713 * M / (29 * 2826625351680) := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  calc (c:ℚ) * 4379 / 2^256 = (c / 2^256) * 4379 := by ring
    _ < (c / 2^256) * (5713 * M / (29 * 2826625351680)) :=
        mul_lt_mul_of_pos_left key (by positivity)
    _ = (c:ℚ) * 5713 / 2^256 * M / (29 * 2826625351680) := by ring

/-- §2 at a usable failure count, through `Alias29.usable` (the mass bound on `live`). -/
theorem acceptance_disjoint_live (hK : P.K = 5713) {X : Type} [Fintype X] [DecidableEq X]
    (a : Finset (_root_.Alias29.S0 X)) (b : Finset (_root_.Alias29.S1 X))
    (c : Finset (_root_.Alias29.S2 X)) (d : Finset _root_.Alias29.S3)
    (hx : Fintype.card X = 512) (ha : a.card ≤ 614407) (hb : b.card ≤ 145) (hc : c.card ≤ 12)
    (hd : d.card ≤ 5) :
    _root_.Uniform2754.Signing.acceptance <
      _root_.Uniform2754.Calls.DigestP.acceptance P * (_root_.Alias29.live a b c d : ℚ) /
        (29 * Alt131.Z) := by
  refine acceptance_disjoint P hK _ ?_
  exact_mod_cast _root_.Alias29.usable a b c d hx ha hb hc hd

#print axioms Law.exists_support_max
#print axioms weak_of_comparison
#print axioms short_of_comparison
#print axioms acceptance_disjoint
#print axioms acceptance_disjoint_live
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
