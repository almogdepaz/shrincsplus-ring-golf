import Uniform2754StatusComparison
import Uniform2754TransportBottomDriverOuterMeterSavings
import Uniform2754TransportBottomDriverOuterMeterQuote
import Uniform2754TransportBottomDriverOuterLaw
/-!
# Status §§6.1–6.3 on the actual classes

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`.

* `class_bill`: (12) from `Trial.exact_billing` at every `i,r,h`, divided by `#Sₖ` and
  averaged, gives (13) with `Oₖ = 0` and `Rₖ` the mean of `actualSide`
  (the option `[Rₖ − Oₖ]₊` of §7.2, the subtraction made before the cast).
* `due_le_tape`: (14) from `Engine.reader_bound`, casts removed.
* `comparison_of_status`: §6.3, `Strong2754P.comparison_of_classes` with the coin law
  `fibre × uniform on Sₖ × fair q` and driver `(E k i T).driver T Q d`, built here.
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

/-! ## Rational means -/

section Means
variable {ι : Type} [Fintype ι] (μ : Law ι)

theorem ev_sum {β : Type} (s : Finset β) (f : ι → β → ℚ) :
    μ.ev (fun i => ∑ b ∈ s, f i b) = ∑ b ∈ s, μ.ev (fun i => f i b) := by
  unfold Law.ev
  simp only [mul_sum]
  exact sum_comm

theorem ev_add (f g : ι → ℚ) : μ.ev (fun i => f i + g i) = μ.ev f + μ.ev g := by
  unfold Law.ev
  simp only [mul_add, sum_add_distrib]

theorem ev_sub (f g : ι → ℚ) : μ.ev (fun i => f i - g i) = μ.ev f - μ.ev g := by
  unfold Law.ev
  simp only [mul_sub, sum_sub_distrib]

theorem ev_le {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) : μ.ev f ≤ μ.ev g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

theorem ev_nonneg {f : ι → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ μ.ev f :=
  sum_nonneg fun i _ => mul_nonneg (μ.pos i) (h i)

theorem ev_zero : μ.ev (fun _ => 0) = 0 := by
  simp [Law.ev]

end Means

/-- The mean over a finite class. -/
def classMean (S : Finset Table) (f : Table → ℚ) : ℚ := (∑ T ∈ S, f T) / S.card

/-- The uniform law on a nonempty class, as a law on all tables. -/
def onClass (S : Finset Table) (hS : S.Nonempty) : Law Table where
  wt T := if T ∈ S then (S.card : ℚ)⁻¹ else 0
  pos T := by
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  unit := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_ne_zero.mpr hS))]

theorem onClass_ev (S : Finset Table) (hS : S.Nonempty) (f : Table → ℚ) :
    (onClass S hS).ev f = classMean S f := by
  unfold Law.ev classMean onClass
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum, div_eq_inv_mul]

theorem classMean_le (S : Finset Table) {f g : Table → ℚ} (h : ∀ T ∈ S, f T ≤ g T) :
    classMean S f ≤ classMean S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem classMean_nonneg (S : Finset Table) {f : Table → ℚ} (h : ∀ T ∈ S, 0 ≤ f T) :
    0 ≤ classMean S f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

/-! ## The class data at every key -/

variable {K ι X : Type} [Fintype ι] [Fintype X] (Q : ℕ)
    (li : K → Law ι) (S : K → Finset Table) (rh : Law X) (pt : X → Starts × DigTab)
    (x : K → ι → Table → Network) (G : K → DigGame)
    (t : ∀ k i r H, Trial Q (x k i) (G k) r H)

/-- The kept reward, mean over `T ∈ Sₖ`, `i` and `(r,h)`. -/
def keptMean (k : K) : ℚ :=
  (li k).ev fun i => classMean (S k) fun T =>
    rh.ev fun z => (t k i (pt z).1 (pt z).2).reward T

/-- `Dₖ` of (13): the mean due. -/
def dueMean (k : K) : ℚ :=
  (li k).ev fun i => classMean (S k) fun T =>
    rh.ev fun z => (t k i (pt z).1 (pt z).2).due T

/-- `Rₖ − Oₖ` of (13): the mean of `actualSide`. -/
def sideMean (k : K) : ℚ :=
  (li k).ev fun i => classMean (S k) fun T =>
    rh.ev fun z => (t k i (pt z).1 (pt z).2).actualSide T

/-- Status (13) from (12): divide by `#Sₖ` and average over `i,r,h`. -/
theorem class_bill (k : K) (hS : (S k).Nonempty)
    (bill : ∀ i r H, (∑ T ∈ S k, ((t k i r H).reward T - (t k i r H).actualSide T -
      (t k i r H).due T)) ≤ 0) :
    keptMean Q li S rh pt x G t k ≤ dueMean Q li S rh pt x G t k + sideMean Q li S rh pt x G t k := by
  unfold keptMean dueMean sideMean
  rw [← ev_add]
  refine ev_le _ fun i => ?_
  have hc : (0 : ℚ) < (S k).card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have h0 := ev_le rh (fun z => bill i (pt z).1 (pt z).2)
  rw [ev_zero, ev_sum] at h0
  simp only [ev_sub] at h0
  unfold classMean
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hc.le
  simp only [sum_sub_distrib] at h0
  linarith

/-- Status (12)–(13) on the actual classes: `exact_billing` at every `i,r,h`. -/
theorem class_bill_of_events (k : K) (hS : (S k).Nonempty) (R : Table) (b : Mask)
    (net : ι → Network) (same : ∀ i U, U ∈ S k → x k i U = net i)
    (eq : ∀ i r H, accepted R ((net i).observed Q (G k) r H) ((net i).cells (G k) r H) b = S k)
    (evt : ∀ i r H, SignalEvents ((net i).observed Q (G k) r H) ((net i).cells (G k) r H) Q
      (t k i r H).sk (t k i r H).oracle (S k) (t k i r H).reward (t k i r H).fee (t k i r H).tag) :
    keptMean Q li S rh pt x G t k ≤ dueMean Q li S rh pt x G t k + sideMean Q li S rh pt x G t k :=
  class_bill Q li S rh pt x G t k hS fun i r H =>
    (t k i r H).exact_billing (S k) R b (net i) (same i) (eq i r H) (evt i r H)

/-- Status (14) at fixed `k,i,T`, casts removed. The tabulated draws of `reader_bound` are
identified with the rational law `rh` through `pt` by `htab` (§5.1). -/
theorem due_le_tape (E : Engine) (k : K) (i : ι) (T : Table) (L : ℕ) (w : Windows.Row)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer))
    (htab : ∀ f : Starts → DigTab → ℚ, (∀ r H, 0 ≤ f r H) →
      (expectedValue (tab (fun (_ : Message) => (config (G k)).r0Dist)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => dd)) fun H => ENNReal.ofReal (f r H : ℝ)) =
      ENNReal.ofReal (rh.ev (fun z => f (pt z).1 (pt z).2) : ℝ))
    (safe : E.c.tree.Safe L) (quiet : (G k).oth = pure false)
    (law : 𝒮[accDist (config (G k))] = 𝒮[dd])
    (cap : ∀ r H, E.invoice (G k) T Q L r H ((t k i r H).due T)) :
    rh.ev (fun z => (t k i (pt z).1 (pt z).2).due T) ≤
      (fair (Q-2)).ev (E.perTape (G k) T Q L w) := by
  have hb := E.reader_bound (G k) T Q L w safe quiet dd law (fun r H => (t k i r H).due T) cap
  rw [htab (fun r H => (t k i r H).due T)
    (fun r H => (x k i T).nonnegative Q (G k) r H (t k i r H).tag T)] at hb
  have hn : (0 : ℚ) ≤ (fair (Q-2)).ev (E.perTape (G k) T Q L w) :=
    ev_nonneg _ (E.nonnegative_quote (G k) T Q L w)
  have := (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr hn)).mp hb
  exact_mod_cast this

/-! ## §6.3: the coin law and the comparison -/

/-- The common coin type `C = (FibTab × Table) × Tape q`. -/
abbrev Coin (ι : Type) (Q : ℕ) := (ι × Table) × Tape (Q-2)

/-- The coin law at k: fibre law, uniform on `Sₖ`, and `fair q`. -/
def coinLaw (hS : ∀ k, (S k).Nonempty) (k : K) : Law (Coin ι Q) :=
  together (together (li k) (onClass (S k) (hS k))) (fair (Q-2))

/-- The driver at a coin. -/
def coinAdv (E : K → ι → Table → Engine) (k : K) (c : Coin ι Q) :
    Adv Salt Message _root_.Alias29.Digest.Answer :=
  (E k c.1.1 c.1.2).driver c.1.2 Q c.2

theorem coinLaw_ev (hS : ∀ k, (S k).Nonempty) (k : K) (f : Coin ι Q → ℚ) :
    (coinLaw Q li S hS k).ev f =
      (li k).ev fun i => classMean (S k) fun T => (fair (Q-2)).ev fun d => f ((i,T),d) := by
  unfold coinLaw
  rw [together_ev, together_ev]
  exact congrArg (Law.ev (li k)) (funext fun i => onClass_ev _ _ _)

/-- The key game: posted masked on strong keys, the scan game on the other usable keys,
and an arbitrary `g0` elsewhere (never used). -/
def keyGame (P : _root_.Alias29.U2754.DigestP.Point) (fail : K → Failures)
    (u : K → Wide.Scan2754P.Input P) (g0 : DigGame) (k : K) : DigGame :=
  if h : strong (fail k) then (Strong2754P.postedMasked P (u k) (fail k) h).game
  else if h' : usable (fail k) then Wide.Scan2754P.game P (Wide.data h') (u k) else g0

/-- (14) averaged over `i` and `T`: `Dₖ` is at most the coin mean of the quote. -/
theorem dueMean_le (hS : ∀ k, (S k).Nonempty) (E : K → ι → Table → Engine) (k : K)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer))
    (htab : ∀ (f : Starts → DigTab → ℚ), (∀ r H, 0 ≤ f r H) →
      (expectedValue (tab (fun (_ : Message) => (config (G k)).r0Dist)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => dd)) fun H => ENNReal.ofReal (f r H : ℝ)) =
      ENNReal.ofReal (rh.ev (fun z => f (pt z).1 (pt z).2) : ℝ))
    (quiet : (G k).oth = pure false)
    (law : 𝒮[accDist (config (G k))] = 𝒮[dd])
    (L : ℕ) (w : Windows.Row)
    (safe : ∀ i, ∀ T ∈ S k, (E k i T).c.tree.Safe L)
    (cap : ∀ i, ∀ T ∈ S k, ∀ r H, (E k i T).invoice (G k) T Q L r H ((t k i r H).due T)) :
    dueMean Q li S rh pt x G t k ≤ (coinLaw Q li S hS k).ev fun c =>
      Strong2754P.quote (Q-2) (G k) (coinAdv Q E k c) L w := by
  rw [coinLaw_ev]
  unfold dueMean
  refine ev_le _ fun i => classMean_le _ fun T hT => ?_
  exact due_le_tape Q rh pt x G t (E k i T) k i T L w dd htab (safe i T hT) quiet
    law (cap i T hT)

variable (P : _root_.Alias29.U2754.DigestP.Point) (fail : K → Failures)
    (u : K → Wide.Scan2754P.Input P) (g0 : DigGame)

/-- Status §6.3: `Comparison` on the actual classes, with `gap k = [Rₖ − Oₖ]₊`
(the mean of `actualSide`), coin law `coinLaw` and driver `coinAdv`. -/
theorem comparison_of_status
    (t : ∀ k i r H, Trial Q (x k i) (keyGame P fail u g0 k) r H)
    (hS : ∀ k, (S k).Nonempty) (E : K → ι → Table → Engine)
    (amount : K → ℝ≥0∞)
    -- §3.2 (6), §5.2 and §6.1: the hypotheses of `exact_billing` on the class
    (R : K → Table) (b : K → Mask) (net : K → ι → Network)
    (same : ∀ k, usable (fail k) → ∀ i U, U ∈ S k → x k i U = net k i)
    (eq : ∀ k, usable (fail k) → ∀ i r H,
      accepted (R k) ((net k i).observed Q (keyGame P fail u g0 k) r H)
        ((net k i).cells (keyGame P fail u g0 k) r H) (b k) = S k)
    (evt : ∀ k, usable (fail k) → ∀ i r H,
      SignalEvents ((net k i).observed Q (keyGame P fail u g0 k) r H)
        ((net k i).cells (keyGame P fail u g0 k) r H) Q
        (t k i r H).sk (t k i r H).oracle (S k) (t k i r H).reward (t k i r H).fee (t k i r H).tag)
    -- §5.1 and (9): the tabulated draws and the decoder law
    (dd : K → ProbComp (Option _root_.Alias29.Digest.Answer))
    (htab : ∀ k, usable (fail k) → ∀ (f : Starts → DigTab → ℚ), (∀ r H, 0 ≤ f r H) →
      (expectedValue (tab (fun (_ : Message) => (config (keyGame P fail u g0 k)).r0Dist)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => dd k)) fun H => ENNReal.ofReal (f r H : ℝ)) =
      ENNReal.ofReal (rh.ev (fun z => f (pt z).1 (pt z).2) : ℝ))
    (quiet : ∀ k, usable (fail k) → (keyGame P fail u g0 k).oth = pure false)
    (law : ∀ k, usable (fail k) → 𝒮[accDist (config (keyGame P fail u g0 k))] = 𝒮[dd k])
    -- §6.2: `tagged`, `capped` and `payable` at every allowed L
    (safe : ∀ k, usable (fail k) → ∀ L, permitted (Q-2) L → ∀ i, ∀ T ∈ S k, (E k i T).c.tree.Safe L)
    (cap : ∀ k, usable (fail k) → ∀ L, permitted (Q-2) L → ∀ i, ∀ T ∈ S k, ∀ r H,
      (E k i T).invoice (keyGame P fail u g0 k) T Q L r H ((t k i r H).due T))
    -- Status (2) and (5)
    (hkept : ∀ k, usable (fail k) → amount k =
      ENNReal.ofReal (keptMean Q li S rh pt x (keyGame P fail u g0) t k : ℝ))
    (hother : ∀ k, ¬ usable (fail k) → amount k ≤ 1) :
    Strong2754P.Comparison P fail (coinLaw Q li S hS) (fun k _ => u k) (coinAdv Q E)
      (fun _ _ => 0) Q amount
      (Strong2754P.residualGap fail (sideMean Q li S rh pt x (keyGame P fail u g0) t)) := by
  refine Strong2754P.comparison_of_classes P fail (coinLaw Q li S hS) (fun k _ => u k) (coinAdv Q E)
    Q amount (keptMean Q li S rh pt x (keyGame P fail u g0) t)
    (dueMean Q li S rh pt x (keyGame P fail u g0) t)
    (sideMean Q li S rh pt x (keyGame P fail u g0) t) (fun _ => 0) hkept ?_ (fun _ => le_rfl)
    ?_ ?_ hother
  · intro k hk
    have := class_bill_of_events Q li S rh pt x (keyGame P fail u g0) t k (hS k) (R k) (b k)
      (net k) (same k hk) (eq k hk) (evt k hk)
    linarith
  · intro L hL w k h
    have hk := Strong2754P.strong_usable h
    have := dueMean_le Q li S rh pt x (keyGame P fail u g0) t hS E k (dd k) (htab k hk) (quiet k hk)
      (law k hk) L w (safe k hk L hL) (cap k hk L hL)
    have hg : keyGame P fail u g0 k = (Strong2754P.postedMasked P (u k) (fail k) h).game :=
      dif_pos h
    rw [hg] at this
    exact this
  · intro w k hs h
    have hL : permitted (Q-2) (2^40) := Or.inl rfl
    have := dueMean_le Q li S rh pt x (keyGame P fail u g0) t hS E k (dd k) (htab k h) (quiet k h)
      (law k h) (2^40) w (safe k h _ hL) (cap k h _ hL)
    have hg : keyGame P fail u g0 k = Wide.Scan2754P.game P (Wide.data h) (u k) := by
      unfold keyGame
      rw [dif_neg hs, dif_pos h]
    rw [hg] at this
    exact this

#print axioms class_bill_of_events
#print axioms due_le_tape
#print axioms dueMean_le
#print axioms comparison_of_status

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
