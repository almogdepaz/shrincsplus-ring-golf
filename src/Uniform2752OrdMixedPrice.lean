import Uniform2754HighSourceOrderedEventOrdLinkLocal
import Uniform2754HighSourceOrderedEventOrdWindowMonotone

/-!
# A target-dependent price for a padded block (item 4, right-hand lemma)

Transcribes the Statement and Proof of `docs/reduction/Uniform2754WorkerThreeMixed.md`. The
existing `local_price` / `one_block` average the book over the target word before multiplying by
anything. Here a nonnegative weight `ρ` on the full target key sits inside that average:

    E[ ρ(W(x)) · P.pay(outcomes k x (4b) y) | jointCell k b z ]
        ≤ E_U[ ρ(targetKey b U) · B(targetKey b U) ],

where `B = Plan.keyPrice` is the book at that key, before averaging:
* `c ≥ 16` (overflow): `bookPay none P.capacity 0` (the phase is dropped, the fee is kept);
* `c < 16`: `P.factor n · bookPay P.phase c (n − c)`. The factor is `(2046/2045)^(n·d)` at a
  forbidden day `d`, and `1` otherwise.

* `pointwise_block`: before averaging over the target, at each fixed ticket `x`,
  `iidValue ≤ H · keyPrice (key x)`. This is the case split of the note's Proof (`book_bound`,
  `book_front_bound`, `book_overflow`, `book_overflow_front`).
* `one_block_rho`: the `ρ`-weighted average over `targetPast`, by `target_le`.
* `local_rho`: the same on `jointCell k b z` (`weight_pair`, `iid_vector`, `iid_const`).
* `marks_rho`: summed over marks `a` with weights `ρ a` and plans `P a`.
* `terms_rho`: the note's (1), the `λ`-weighted sum over terms, in weight form.
* `pad_pointwise` and `keyPrice_pad`: the ordinary row padded to any larger away count `t`
  (the note's `q − max(c,m)`) at every target key, from the inside of `away_increasing`.

The note's remark on a paid forbidden day (`B = 0`) is a sharpening that is not used here:
`bookPay` with the phase is already an upper bound. Warm terms are terms with their own plan
(paid bit `h`, `extra + 2`) and a nonnegative fee in `λ`, so `terms_rho` covers them.

Named hypotheses: `ρ ≥ 0`, `λ ≥ 0`, and `Plan.Valid` at the free population (as in
`local_price`). Joint satisfiability: `ρ = 0` and any valid plan, e.g. capacity `n`, all fees
`0` and tail `0`. Nothing physical is assumed; the comparison from a pinned history to the free
experiment stays outside, as in the note.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

/-- The book of a plan at one target key, before averaging (the note's `B`). -/
def Plan.keyPrice (P : Plan) (k : Fin 3) (b : Fin 11) (n c : ℕ) (w : Days → ℚ) : ℚ :=
  if 16 ≤ c then bookPay k (4*b.val) none P.capacity 0 P.paid P.fee P.tail P.extra w
  else P.factor n * bookPay k (4*b.val) P.phase c (n-c) P.paid P.fee P.tail P.extra w

theorem weight_mul_left {X : Type} [Fintype X] (K : X → Prop) (F : X → ℚ) (c : ℚ) :
    weight K (fun y => c * F y) = c * weight K F := by
  unfold weight avg
  rw [←mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases hy : K y <;> simp [hy]

theorem weight_sum {X A : Type} [Fintype X] (K : X → Prop) (S : Finset A) (F : A → X → ℚ) :
    weight K (fun y => ∑ a ∈ S, F a y) = ∑ a ∈ S, weight K (F a) := by
  unfold weight avg
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases hy : K y <;> simp [hy]

variable (k : Fin 3) (b : Fin 11)

/-- At a fixed ticket, before the target average. -/
theorem pointwise_block (x : Ticket) (xs : List Helper) (P : Plan)
    (h : ∀ i ∈ xs, readyFree k x b i) (hp : P.Valid xs.length) :
    iidValue k x (4*b.val) xs P.pay ≤
      (xs.map (fun i => probability i.keep)).prod *
        P.keyPrice k b xs.length (statusCount xs true) (targetKey b (readWord b x)) := by
  rw [show targetKey b (readWord b x) = frequency (wordDigits b (readWord b x)) (wordDigits b) from rfl]
  unfold Plan.keyPrice Plan.pay
  by_cases hc : 16 ≤ statusCount xs true
  · rw [if_pos hc]
    cases he : P.phase with
    | none =>
      exact book_overflow k x b xs P.capacity _ _ _ _ hp.size h hp.fees hp.nn hp.mono
    | some d =>
      exact book_overflow_front k x b xs P.capacity _ _ _ _ d hp.size h hp.fees hp.nn hp.mono
  · rw [if_neg hc, ← status_total]
    unfold Plan.factor
    cases he : P.phase with
    | none =>
      simpa only [one_mul] using book_bound k x b xs P.paid P.fee P.tail P.extra h hp.fees hp.nn hp.mono
    | some d =>
      have hu := book_front_bound k x b xs P.paid P.fee P.tail P.extra d h hp.fees hp.nn hp.mono
      simp only at hu ⊢
      have e : (xs.map (fun i => probability i.keep)).prod * ((2046/2045 : ℚ)^(xs.length * d.val) *
          bookPay k (4*b.val) (some d) (statusCount xs true) (statusCount xs false) P.paid P.fee P.tail
            P.extra (frequency (wordDigits b (readWord b x)) (wordDigits b))) =
          (2046/2045 : ℚ)^(xs.length * d.val) * ((xs.map (fun i => probability i.keep)).prod *
          bookPay k (4*b.val) (some d) (statusCount xs true) (statusCount xs false) P.paid P.fee P.tail
            P.extra (frequency (wordDigits b (readWord b x)) (wordDigits b))) := by
        ring
      rw [e]
      exact hu

/-- The `ρ`-weighted block over the target past. -/
theorem one_block_rho (x : Ticket) (xs : List Helper) (P : Plan)
    (ρ : (Days → ℚ) → ℚ) (hρ : ∀ w, 0 ≤ ρ w)
    (h : ∀ i ∈ xs, readyFree k x b i) (hp : P.Valid xs.length) :
    weight (targetPast k b x)
        (fun w => ρ (targetKey b (readWord b w)) * iidValue k w (4*b.val) xs P.pay) ≤
      probability (targetPast k b x) * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b)
          (fun w => ρ w * P.keyPrice k b xs.length (statusCount xs true) w)) := by
  apply target_le b (targetPast k b x) (past_stable k b x)
  intro w hw
  have pt := pointwise_block k b w xs P (past_all k b x xs h w hw) hp
  have := mul_le_mul_of_nonneg_left pt (hρ (targetKey b (readWord b w)))
  linarith

/-- The same on `jointCell`: the note's `L` for one mark, in weight form. -/
theorem local_rho {n : ℕ} (z : Population n) (P : Plan) (hp : P.Valid n)
    (ρ : (Days → ℚ) → ℚ) (hρ : ∀ w, 0 ≤ ρ w) :
    weight (jointCell k b z) (fun w => ρ (targetKey b (readWord b w.1)) * evaluate k b P w) ≤
      weight (jointCell k b z) (fun _ => targetMix (targetKey b)
        (fun w => ρ w * P.keyPrice k b n (atCount k (4*b.val) z) w)) := by
  let v : Fin n → Helper := fun i => historyHelper k b z.1 (z.2 i)
  let xs := List.ofFn v
  have hr : ∀ i ∈ xs, readyFree k z.1 b i := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact history_ready k b z.1 (z.2 j)
  have hl : xs.length = n := List.length_ofFn
  have hc : statusCount xs true = atCount k (4*b.val) z := by
    unfold statusCount atCount xs
    rw [List.map_ofFn]
    rfl
  have hu := one_block_rho k b z.1 xs P ρ hρ hr (hl.symm ▸ hp)
  rw [hl,hc] at hu
  let r := targetMix (targetKey b) (fun w => ρ w * P.keyPrice k b n (atCount k (4*b.val) z) w)
  have he : weight (helperCell k b z) (fun _ => r) =
      (xs.map (fun i => probability i.keep)).prod * r := by
    rw [←iid_const k z.1 (4*b.val),iid_vector]
    rfl
  unfold jointCell evaluate
  rw [weight_pair,weight_pair,he,weight_const]
  simp_rw [weight_mul_left]
  simp only [xs,iid_vector] at hu
  exact hu

/-- Summed over marks: the note's `L` with `Σ_a ρ(W,a) P(a).pay`. -/
theorem marks_rho {A : Type} (S : Finset A) {n : ℕ} (z : Population n) (P : A → Plan)
    (hp : ∀ a ∈ S, (P a).Valid n) (ρ : A → (Days → ℚ) → ℚ) (hρ : ∀ a w, 0 ≤ ρ a w) :
    weight (jointCell k b z)
        (fun w => ∑ a ∈ S, ρ a (targetKey b (readWord b w.1)) * evaluate k b (P a) w) ≤
      probability (jointCell k b z) * ∑ a ∈ S, targetMix (targetKey b)
        (fun w => ρ a w * (P a).keyPrice k b n (atCount k (4*b.val) z) w) := by
  rw [weight_sum, mul_sum]
  apply sum_le_sum
  intro a ha
  have := local_rho k b z (P a) (hp a ha) (ρ a) (hρ a)
  rwa [weight_const] at this

/-- The note's (1): the `λ`-weighted sum over terms, each with its own history and plans. -/
theorem terms_rho {T A : Type} (L : Finset T) (lam : T → ℚ) (hlam : ∀ l, 0 ≤ lam l)
    (S : T → Finset A) (n : T → ℕ) (z : (l : T) → Population (n l)) (P : T → A → Plan)
    (hp : ∀ l, ∀ a ∈ S l, (P l a).Valid (n l)) (ρ : T → A → (Days → ℚ) → ℚ)
    (hρ : ∀ l a w, 0 ≤ ρ l a w) :
    ∑ l ∈ L, lam l * weight (jointCell k b (z l))
        (fun w => ∑ a ∈ S l, ρ l a (targetKey b (readWord b w.1)) * evaluate k b (P l a) w) ≤
      ∑ l ∈ L, lam l * (probability (jointCell k b (z l)) * ∑ a ∈ S l, targetMix (targetKey b)
        (fun w => ρ l a w * (P l a).keyPrice k b (n l) (atCount k (4*b.val) (z l)) w)) := by
  apply sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left (marks_rho k b (S l) (z l) (P l) (hp l) (ρ l) (hρ l)) (hlam l)

/-- Padding at a fixed target key: more away rows cost more (inside of `away_increasing`). -/
theorem pad_pointwise (paid : Res) (fee : Fin 4 → ℚ) (v : ℕ → ℚ) (g : ℕ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ v i) (hm : ∀ i < 16, v i ≤ v (i+1))
    (c n t : ℕ) (h : n ≤ t) (u : WordIndex b) :
    bookPay k (4*b.val) none c n paid fee v g (targetKey b u) ≤
      bookPay k (4*b.val) none c t paid fee v g (targetKey b u) := by
  let x := writeWord b default u
  have hx : readWord b x = u := read_write b _ _
  rw [←hx,←ordinary_group,←ordinary_group]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.replicate_add,←List.append_assoc]
  apply extend_table k _ _ _ _ _ hf hn hm
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [(List.mem_replicate.mp hr).2]
      exact uniform_normal x b _
    rw [(List.mem_replicate.mp hr).2]
    exact uniform_normal x b _
  intro r hr
  rw [(List.mem_replicate.mp hr).2]
  exact uniform_normal x b _

/-- The ordinary row of the table at any padded away count `t ≥ n − c` (the note's
`q − max(c,m)`), with `ρ` inside the target average. -/
theorem keyPrice_pad (P : Plan) (n0 c t : ℕ) (hph : P.phase = none) (hv : P.Valid n0) (hc : c < 16) (ht : n0 - c ≤ t)
    (ρ : (Days → ℚ) → ℚ) (hρ : ∀ w, 0 ≤ ρ w) :
    targetMix (targetKey b) (fun w => ρ w * P.keyPrice k b n0 c w) ≤
      targetMix (targetKey b) (fun w => ρ w *
        bookPay k (4*b.val) none c t P.paid P.fee P.tail P.extra w) := by
  rw [←avg_targets,←avg_targets]
  apply avgMono
  intro u
  unfold Plan.keyPrice Plan.factor
  rw [if_neg (by omega), hph, one_mul]
  exact mul_le_mul_of_nonneg_left
    (pad_pointwise k b P.paid P.fee P.tail P.extra hv.fees hv.nn hv.mono c _ t ht u) (hρ _)

#print axioms weight_mul_left
#print axioms weight_sum
#print axioms pointwise_block
#print axioms one_block_rho
#print axioms local_rho
#print axioms marks_rho
#print axioms terms_rho
#print axioms pad_pointwise
#print axioms keyPrice_pad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
