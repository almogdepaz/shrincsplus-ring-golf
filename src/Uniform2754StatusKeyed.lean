import Uniform2754StatusAmount
import Uniform2754TransportBottomDriverOuterPhysicalDispatch
/-!
# Status §§3.2 and 5.1 discharged: the adapter dispatch and the tabulated draws

Status note `docs/reduction/Uniform2754WorkerThreeStatus.md`.

* `tab_draws` (§5.1): the draws `tab r0Dist`, `tab (decodeLaw dec)` of `reader_bound` are
  exactly the rational law `drawLaw dec` (uniform starts × independent option table).
* `quietInput` (§5.1): uₖ with carry τ and `pure false` for the other experiment.
* `plugged_status`, `chunk_plug` ((6) of §3.2): the adapter `Fresh.plugged` keeps the status, so
  `Sₖ = chunk x.status Rₑ b` is the same class at every fibre table i.
* `comparison_of_plugged`: `Strong2754P.Comparison` with amount (5); the inputs left are
  `hS` (nonempty classes, the key subtype of §3.1) and `valid` (§5.2).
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

/-! ## §5.1: the tabulated draws as a rational law -/

theorem probOutput_sampleFnD {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : α → ProbComp β) (f : α → β) :
    Pr[= f | sampleFnD L dflt m] =
      @ite _ (∀ a ∉ L, f a = dflt) (Classical.dec _) (∏ a ∈ L.toFinset, Pr[= f a | m a]) 0 := by
  induction L generalizing f with
  | nil =>
    show Pr[= f | (pure (fun _ => dflt) : ProbComp (α → β))] = _
    rw [probOutput_pure]
    rcases Classical.em (∀ a, f a = dflt) with h | h
    · rw [if_pos (funext h), if_pos (fun a _ => h a), List.toFinset_nil, prod_empty]
    · rw [if_neg (fun e => h (fun a => congrFun e a)), if_neg (fun e => h (fun a => e a (by simp)))]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd⟩ := hnd
    simp only [sampleFnD, probOutput_bind_eq_tsum, probOutput_pure]
    let g0 := Function.update f a dflt
    have inner : ∀ v, (∑' g, Pr[= g | sampleFnD rest dflt m] *
        (if f = Function.update g a v then 1 else 0)) =
        if v = f a then Pr[= g0 | sampleFnD rest dflt m] else 0 := by
      intro v
      rw [tsum_eq_single g0]
      · rcases Classical.em (v = f a) with hv | hv
        · rw [if_pos hv, if_pos (by subst hv; simp [g0]), mul_one]
        · rw [if_neg hv, if_neg (fun e => hv (by rw [e]; simp)), mul_zero]
      · intro g hg
        rcases Classical.em (f = Function.update g a v) with e | e
        · rw [if_pos e, mul_one]
          rcases Classical.em (g a = dflt) with hga | hga
          · exact absurd (by
              funext x
              rcases Classical.em (x = a) with hx | hx
              · subst hx; simp [g0, hga]
              · simp [g0, hx, e]) hg
          · rw [ih hnd g, if_neg (fun h => hga (h a ha))]
        · rw [if_neg e, mul_zero]
    simp only [inner]
    rw [tsum_eq_single (f a)]
    · rw [if_pos rfl, ih hnd g0]
      have hcond : (∀ x ∉ rest, g0 x = dflt) ↔ ∀ x ∉ a :: rest, f x = dflt := by
        constructor
        · intro h x hx
          have hxa : x ≠ a := fun e => hx (by simp [e])
          have := h x (fun m => hx (List.mem_cons_of_mem a m))
          simpa [g0, hxa] using this
        · intro h x hx
          rcases Classical.em (x = a) with hxa | hxa
          · subst hxa; simp [g0]
          · simp only [g0, Function.update_of_ne hxa]
            exact h x (by simp [hxa, hx])
      rcases Classical.em (∀ x ∉ a :: rest, f x = dflt) with c | c
      · rw [if_pos (hcond.mpr c), if_pos c, List.toFinset_cons,
          prod_insert (by simpa using ha)]
        congr 1
        refine prod_congr rfl fun x hx => ?_
        have hxa : x ≠ a := fun e => ha (by simpa [e] using hx)
        simp [g0, hxa]
      · rw [if_neg (fun h => c (hcond.mp h)), if_neg c, mul_zero]
    · intro v hv
      rw [if_neg hv, mul_zero]

theorem probOutput_tab {α β : Type} [Fintype α] [DecidableEq α] [Inhabited β]
    (m : α → ProbComp β) (f : α → β) :
    Pr[= f | tab m] = ∏ a, Pr[= f a | m a] := by
  unfold tab
  rw [probOutput_sampleFnD _ (allOf_nodup α), if_pos (fun a h => absurd (mem_allOf a) h)]
  congr 1
  ext a
  simp [mem_allOf]

/-- The rational law of a table with independent entries of law `p a`. -/
def tabLaw {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (p : α → β → ℚ)
    (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b = 1) : Law (α → β) where
  wt f := ∏ a, p a (f a)
  pos f := prod_nonneg fun a _ => hp a (f a)
  unit := by
    rw [← Fintype.prod_sum (fun a b => p a b)]
    simp [h1]

theorem ev_tab {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Inhabited β]
    (m : α → ProbComp β) (p : α → β → ℚ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b = 1)
    (hm : ∀ a b, Pr[= b | m a] = ENNReal.ofReal (p a b : ℝ))
    (F : (α → β) → ℚ) (hF : ∀ f, 0 ≤ F f) :
    expectedValue (tab m) (fun f => ENNReal.ofReal (F f : ℝ)) =
      ENNReal.ofReal ((tabLaw p hp h1).ev F : ℝ) := by
  rw [expectedValue_def, tsum_fintype]
  unfold Law.ev tabLaw
  dsimp only
  rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg
    (fun f _ => Rat.cast_nonneg.mpr (mul_nonneg (prod_nonneg fun a _ => hp a (f a)) (hF f)))]
  refine sum_congr rfl fun f _ => ?_
  rw [probOutput_tab, Rat.cast_mul,
    ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (prod_nonneg fun a _ => hp a (f a))), Rat.cast_prod,
    ENNReal.ofReal_prod_of_nonneg (fun a _ => Rat.cast_nonneg.mpr (hp a (f a)))]
  simp only [hm]

/-- The salt weights: uniform. -/
def saltP (_ : Message) (_ : Salt) : ℚ := (Fintype.card Salt : ℚ)⁻¹

theorem saltP_sum (m : Message) : ∑ s, saltP m s = 1 := by
  simp only [saltP, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem saltP_prob (m : Message) (s : Salt) :
    Pr[= s | ($ᵗ Salt : ProbComp Salt)] = ENNReal.ofReal (saltP m s : ℝ) := by
  rw [probOutput_uniformSample, saltP, Rat.cast_inv, Rat.cast_natCast,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- The option weights: `#{x | dec x = o} / 2^256`. -/
def decP (dec : BitVec 256 → Option _root_.Alias29.Digest.Answer) (_ : Salt × Message)
    (o : Option _root_.Alias29.Digest.Answer) : ℚ :=
  ((univ.filter fun x => dec x = o).card : ℚ) / Fintype.card (BitVec 256)

theorem decP_sum (dec : BitVec 256 → Option _root_.Alias29.Digest.Answer) (q : Salt × Message) :
    ∑ o, decP dec q o = 1 := by
  simp only [decP, ← sum_div]
  rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (dec x)), card_univ]

theorem decP_prob (dec : BitVec 256 → Option _root_.Alias29.Digest.Answer) (q : Salt × Message)
    (o : Option _root_.Alias29.Digest.Answer) :
    Pr[= o | decodeLaw dec] = ENNReal.ofReal (decP dec q o : ℝ) := by
  unfold decodeLaw
  rw [probOutput_map, probEvent_uniformSample, decP, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- The law of `(r,h)` at a decoder: uniform starts, independent option table. -/
def drawLaw (dec : BitVec 256 → Option _root_.Alias29.Digest.Answer) : Law (Starts × DigTab) :=
  Outer.together (tabLaw saltP (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) saltP_sum)
    (tabLaw (decP dec) (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (decP_sum dec))

/-- §5.1: the tabulated draws of `reader_bound` are exactly `drawLaw dec`. -/
theorem tab_draws (G : DigGame) (dec : BitVec 256 → Option _root_.Alias29.Digest.Answer)
    (f : Starts → DigTab → ℚ) (hf : ∀ r H, 0 ≤ f r H) :
    (expectedValue (tab (fun (_ : Message) => (config G).r0Dist)) fun r =>
      expectedValue (tab (fun (_ : Salt × Message) => decodeLaw dec)) fun H => ENNReal.ofReal (f r H : ℝ)) =
    ENNReal.ofReal ((drawLaw dec).ev (fun z => f z.1 z.2) : ℝ) := by
  have inner : ∀ r, expectedValue (tab (fun (_ : Salt × Message) => decodeLaw dec))
      (fun H => ENNReal.ofReal (f r H : ℝ)) =
      ENNReal.ofReal ((tabLaw (decP dec) (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (decP_sum dec)).ev (f r) : ℝ) :=
    fun r => ev_tab _ _ _ _ (fun q o => decP_prob dec q o) (f r) (hf r)
  simp only [inner]
  rw [show (config G).r0Dist = ($ᵗ Salt : ProbComp Salt) from rfl,
    ev_tab _ _ _ _ (fun m s => saltP_prob m s) _ (fun r => ev_nonneg _ (hf r)), drawLaw,
    Outer.together_ev]

/-! ## §5.1: the input with the other experiment `pure false` -/

/-- uₖ with carry τ and `pure false` for the other experiment. -/
def quietInput {P : _root_.Alias29.U2754.DigestP.Point} (c : _root_.Alias29.U2754.DigestP.Carry P) :
    Wide.Scan2754P.Input P :=
  ⟨c, pure false, by
    simp only [expectedValue_pure]
    rw [ind_of_not (by simp)]
    exact bot_le⟩

/-! ## §3.2 (6): the adapter keeps the status -/

theorem plugged_status {Q : ℕ} (z : Dispatch Q) (j : FibTab) :
    (Strong2754.Fresh.plugged z j).status = z.status := by
  unfold Dispatch.status Strong2754.Fresh.plugged Strong2754.Fresh.adapter
  funext R U
  exact Strong2754.Fresh.seen_unchanged _ _ Q U

/-! ## The comparison with every §§3–6 input but `valid` -/

variable {K : Type} (Q : ℕ) (li : K → Law FibTab)
    (P : _root_.Alias29.U2754.DigestP.Point) (fail : K → Failures)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P) (g0 : DigGame)
    (Z : K → Dispatch Q) (R : K → Table) (b : K → Mask)
    (sk : K → FibTab → Starts → DigTab → SecretKey)
    (oracle : K → FibTab → Starts → DigTab → Table → Hash)
    (All : K → FibTab → Starts → DigTab → Table → Prop)

/-- The class `Sₖ = chunk x.status Rₑ b`. -/
def classAt (k : K) : Finset Table := chunk (Z k).status (R k) (b k)

/-- The dispatch at k, i: the adapter of `Zₖ` at the fibre table i. -/
def plugAt (k : K) (i : FibTab) : Dispatch Q := Strong2754.Fresh.plugged (Z k) i

/-- The input uₖ. -/
def inputAt (k : K) : Wide.Scan2754P.Input P := quietInput (carry k)

/-- The law of `r,h` at k. -/
def drawAt (k : K) : Law (Starts × DigTab) := drawLaw (decoderP P (inputAt P carry k) (fail k))

theorem chunk_plug (k : K) (i : FibTab) :
    chunk (plugAt Q Z k i).status (R k) (b k) = classAt Q Z R b k := by
  unfold plugAt classAt
  rw [plugged_status]

/-- Status §§3.1–6.3 with the adapter dispatch, uniform `r` and the decoder table `h`. The
only inputs left are `hS` (the key subtype) and `valid` (§5.2). -/
theorem comparison_of_plugged (hS : ∀ k, (classAt Q Z R b k).Nonempty)
    (valid : ValidInput Q (classAt Q Z R b) (plugAt Q Z) sk oracle All) :
    Strong2754P.Comparison P fail (coinLaw Q li (classAt Q Z R b) hS) (fun k _ => inputAt P carry k)
      (coinAdv Q (engineAt Q (plugAt Q Z))) (fun _ _ => 0) Q
      (fun k => statusAmount Q li (classAt Q Z R b) (drawAt P fail carry k) (fun z => z)
        (plugAt Q Z) sk oracle All k)
      (Strong2754P.residualGap fail (fun k => sideMean Q li (classAt Q Z R b) (drawAt P fail carry k)
        (fun z => z) (fun k i => (plugAt Q Z k i).applyAt) (keyGame P fail (inputAt P carry) g0)
        (keptTrial Q (classAt Q Z R b) P fail (inputAt P carry) g0 (plugAt Q Z) sk oracle All valid) k)) := by
  let S := classAt Q Z R b
  let D := plugAt Q Z
  let u := inputAt P carry
  let G := keyGame P fail u g0
  let x : K → FibTab → Table → Network := fun k i => (D k i).applyAt
  let t := keptTrial Q S P fail u g0 D sk oracle All valid
  have htab : ∀ k (f : Starts → DigTab → ℚ), (∀ r H, 0 ≤ f r H) →
      (expectedValue (tab (fun (_ : Message) => (config (G k)).r0Dist)) fun r =>
        expectedValue (tab (fun (_ : Salt × Message) => decodeLaw (decoderP P (u k) (fail k))))
          fun H => ENNReal.ofReal (f r H : ℝ)) =
      ENNReal.ofReal ((drawAt P fail carry k).ev (fun z => f ((fun z => z) z).1 ((fun z => z) z).2) : ℝ) :=
    fun k f hf => tab_draws (G k) _ f hf
  have hq : ∀ k, usable (fail k) → (G k).oth = pure false :=
    fun k hk => keyGame_quiet P fail u g0 (fun _ => rfl) k hk
  have hl : ∀ k, usable (fail k) → 𝒮[accDist (config (G k))] = 𝒮[decodeLaw (decoderP P (u k) (fail k))] :=
    fun k hk => keyGame_law P fail u g0 k hk
  have safe : ∀ k L, permitted (Q-2) L → ∀ i, ∀ T ∈ S k, (engineAt Q D k i T).c.tree.Safe L :=
    fun k L hL i T _ => ((D k i).applyAt T).capped Q T L hL
  have cap : ∀ k L, permitted (Q-2) L → ∀ i, ∀ T ∈ S k, ∀ r H,
      (engineAt Q D k i T).invoice (G k) T Q L r H ((t k i r H).due T) :=
    fun k L hL i T _ r H => ((D k i).applyAt T).payable Q (G k) r H _ T L hL
      (fun d => ((D k i).applyAt T).tagged Q (G k) r H T d L hL)
  refine Strong2754P.comparison_of_classes P fail (coinLaw Q li S hS) (fun k _ => u k)
    (coinAdv Q (engineAt Q D)) Q
    (fun k => statusAmount Q li S (drawAt P fail carry k) (fun z => z) D sk oracle All k)
    (fun k => keptMean Q li S (drawAt P fail carry k) (fun z => z) x G t k)
    (fun k => dueMean Q li S (drawAt P fail carry k) (fun z => z) x G t k)
    (fun k => sideMean Q li S (drawAt P fail carry k) (fun z => z) x G t k) (fun _ => 0)
    (fun k _ => kept_eq Q li S (drawAt P fail carry k) (fun z => z) P fail u g0 D sk oracle All valid k)
    ?_ (fun _ => le_rfl) ?_ ?_
    (fun k _ => amount_le_one Q li S (drawAt P fail carry k) (fun z => z) D sk oracle All hS k)
  · intro k _
    have hb := class_bill_of_events Q li S (drawAt P fail carry k) (fun z => z) x G t k (hS k) (R k) (b k)
      (fun i => (D k i).select (R k) (b k))
      (fun i => by
        have e := (D k i).uniform (R k) (b k)
        rw [chunk_plug] at e
        exact e)
      (fun i r H => by
        have e := (D k i).exact_mask (G k) r H (R k) (b k)
        dsimp only at e
        rw [chunk_plug] at e
        exact e)
      (fun i r H => by
        have e := keptEvents (D k i) (G k) r H
          ((D k i).adjustedRetained (G k) r H (sk k i r H) (oracle k i r H)
            (keepAt S All k i r H) (valid k i r H)) (R k) (b k)
        rw [chunk_plug] at e
        exact e)
    linarith
  · intro L hL w k h
    have hk := Strong2754P.strong_usable h
    have := dueMean_le Q li S (drawAt P fail carry k) (fun z => z) x G t hS (engineAt Q D) k
      (decodeLaw (decoderP P (u k) (fail k))) (htab k) (hq k hk) (hl k hk) L w
      (safe k L hL) (cap k L hL)
    have hg : G k = (Strong2754P.postedMasked P (u k) (fail k) h).game := dif_pos h
    rw [hg] at this
    exact this
  · intro w k hs h
    have hL : permitted (Q-2) (2^40) := Or.inl rfl
    have := dueMean_le Q li S (drawAt P fail carry k) (fun z => z) x G t hS (engineAt Q D) k
      (decodeLaw (decoderP P (u k) (fail k))) (htab k) (hq k h) (hl k h) (2^40) w
      (safe k _ hL) (cap k _ hL)
    have hg : G k = Wide.Scan2754P.game P (Wide.data h) (u k) := by
      show keyGame P fail u g0 k = _
      unfold keyGame
      rw [dif_neg hs, dif_pos h]
    rw [hg] at this
    exact this

#print axioms probOutput_sampleFnD
#print axioms tab_draws
#print axioms plugged_status
#print axioms comparison_of_plugged

end StatusClasses
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
