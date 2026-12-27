import Uniform2754HighSourceOrderedEventOrdWindowSlots
import Uniform2754HighSourceOrderedEventOrdWindowMonotone
import Uniform2754HighSourceOrderedEventOrdSortOverflow
import Uniform2754HighSourceOrderedEventOrdSortBound
import Uniform2754HighSourceOrderedEventOrdLinkLocal
import Uniform2754HighSourceOrderedEventOrdTargetAverage
import Uniform2754HighSourceOrderedEventOrdLinkPlan

/-!
# A target-dependent price for a padded block (obligations item 4, right-hand lemma)

Transcribes statement (1) of `docs/reduction/Uniform2754WorkerThreeMixed.md`.

* `mixedBook k b P m c w` is the table of the note at target key `w`:
  - a paid forbidden day gives 0 in every row;
  - for `c < 16`, an ordinary row has `c` centers and `q − max(c, m)` away;
  - for `c < 16` at a forbidden day `d`, the row has `c` centers, `q − m − c` away and the
    factor `(2046/2045)^((q−m)·d)`;
  - for `c = 16`, the row has `q` centers and 0 away, and the phase is dropped.
* `bookAt` is the bound at one fixed ticket, before the target average: `frontGroup` vanishes,
  then `book_bound` with `ordinary_group` and `extend_table`, `book_front_bound`, or
  `book_overflow(_front)`.
* `mixed_book` is (1) for one term: for nonnegative weights `ρ(w, a)` over any finite family of
  plans `P a` sharing the slot history `s`,
  `weight (jointCell) (Σ_a ρ(W x, a) · evaluate (P a)) ≤ Pr(jointCell) · E_U Σ_a ρ · mixedBook`.
  The proof uses `target_le`, `past_stable`, `weight_pair` and `iid_vector`.
* `mixed_book_sum` sums terms with coefficients `λ ≥ 0` in conditional form.

How the note's rules enter:
- Warm days are plans in the same family: set paid bit `h`, `extra := g + 2`, eligibility in
  `ρ`.
- Fee one at a forbidden day is the caller's choice. Every row, overflow included, uses the
  plan's own fee, and the inequality holds for any fee in `[0, 1]`.

Hypotheses, jointly satisfiable: any `WindowRow.Slots` instance, plans `B.plan q v a` with
`B.Checked` (which gives `Plan.Valid`), and `ρ = 0`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The book price of one plan at a target key: the table of the note. -/
def mixedBook (k : Fin 3) (b : Fin 11) (P : Plan) (m c : ℕ) (w : Days → ℚ) : ℚ :=
  match P.phase with
  | some d =>
      if P.paid d then 0 else
      if 16 ≤ c then bookPay k (4*b.val) none P.capacity 0 P.paid P.fee P.tail P.extra w
      else (2046/2045 : ℚ)^((P.capacity-m)*d.val) *
        bookPay k (4*b.val) (some d) c (P.capacity-m-c) P.paid P.fee P.tail P.extra w
  | none =>
      if 16 ≤ c then bookPay k (4*b.val) none P.capacity 0 P.paid P.fee P.tail P.extra w
      else bookPay k (4*b.val) none c (P.capacity - max c m) P.paid P.fee P.tail P.extra w

theorem frontPaidZero (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ) (d : Fin 4)
    (hd : paid d = true) (l : List Outcome) : frontGroup paid fee tail g d l = 0 := by
  unfold frontGroup
  rw [if_pos]
  simp [collected, hd]

theorem iidZero (k : Fin 3) (x : Ticket) (a : ℕ) (xs : List Helper) (F : Payout)
    (hF : ∀ l, F l = 0) : iidValue k x a xs F = 0 := by
  unfold iidValue
  simp only [hF]
  rw [weight_const, mul_zero]

theorem prodNN (xs : List Helper) : 0 ≤ (xs.map (fun i => probability i.keep)).prod := by
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact probNN _

variable (k : Fin 3) (b : Fin 11)

/-- The bound at one fixed ticket, before averaging the target. -/
theorem bookAt (x : Ticket) (xs : List Helper) (P : Plan) (m c : ℕ)
    (h : ∀ i ∈ xs, readyFree k x b i) (hv : P.Valid xs.length)
    (hc : c = min 16 (statusCount xs true))
    (haway : xs.length - c ≤ P.capacity - max c m)
    (hfront : P.phase ≠ none → xs.length = P.capacity - m) :
    iidValue k x (4*b.val) xs P.pay ≤
      (xs.map (fun i => probability i.keep)).prod *
        mixedBook k b P m c (targetKey b (readWord b x)) := by
  have hpr := prodNN xs
  unfold mixedBook Plan.pay
  cases hph : P.phase with
  | some d =>
    simp only []
    by_cases hd : P.paid d = true
    · rw [if_pos hd, mul_zero]
      exact le_of_eq (iidZero k x _ xs _ (frontPaidZero _ _ _ _ d hd))
    · rw [if_neg hd]
      by_cases h16 : 16 ≤ c
      · rw [if_pos h16]
        exact book_overflow_front k x b xs P.capacity P.paid P.fee P.tail P.extra d hv.size h
          hv.fees hv.nn hv.mono
      · rw [if_neg h16]
        have hcnt : statusCount xs true = c := by omega
        have hn := hfront (by simp [hph])
        have hu := book_front_bound k x b xs P.paid P.fee P.tail P.extra d h hv.fees hv.nn hv.mono
        rw [status_total, hcnt, hn] at hu
        refine hu.trans (le_of_eq ?_)
        unfold targetKey
        ring
  | none =>
    simp only []
    by_cases h16 : 16 ≤ c
    · rw [if_pos h16]
      exact book_overflow k x b xs P.capacity P.paid P.fee P.tail P.extra hv.size h
        hv.fees hv.nn hv.mono
    · rw [if_neg h16]
      have hcnt : statusCount xs true = c := by omega
      have hu := book_bound k x b xs P.paid P.fee P.tail P.extra h hv.fees hv.nn hv.mono
      rw [status_total, hcnt] at hu
      refine hu.trans (mul_le_mul_of_nonneg_left ?_ hpr)
      change bookPay k (4*b.val) none c (xs.length - c) P.paid P.fee P.tail P.extra
          (targetKey b (readWord b x)) ≤ _
      rw [← ordinary_group k b P.paid P.fee P.tail P.extra x c,
        ← ordinary_group k b P.paid P.fee P.tail P.extra x c]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le haway
      rw [he, List.replicate_add, ← List.append_assoc]
      apply extend_table k _ _ _ _ _ hv.fees hv.nn hv.mono
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · rw [(List.mem_replicate.mp hr).2]
          exact uniform_normal x b _
        rw [(List.mem_replicate.mp hr).2]
        exact uniform_normal x b _
      intro r hr
      rw [(List.mem_replicate.mp hr).2]
      exact uniform_normal x b _

theorem weightSum {X A : Type} [Fintype X] [Fintype A] (K : X → Prop) (c : A → ℚ)
    (F : A → X → ℚ) :
    weight K (fun y => ∑ a, c a * F a y) = ∑ a, c a * weight K (F a) := by
  unfold weight avg
  simp only [mul_div_assoc']
  rw [← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Statement (1) for one term: target-dependent weights `ρ` over any finite family of plans. -/
theorem mixed_book {A : Type} [Fintype A] {B : WindowRow} {q m c : ℕ}
    (s : B.Slots k b q m c) (P : A → Plan) (hph : ∀ a, (P a).phase = B.phase)
    (hcap : ∀ a, (P a).capacity = q) (hv : ∀ a, (P a).Valid s.n)
    (ρ : (Days → ℚ) → A → ℚ) (hρ : ∀ w a, 0 ≤ ρ w a) :
    weight (jointCell k b s.z)
        (fun y => ∑ a, ρ (targetKey b (readWord b y.1)) a * evaluate k b (P a) y) ≤
      probability (jointCell k b s.z) *
        targetMix (targetKey b) (fun w => ∑ a, ρ w a * mixedBook k b (P a) m c w) := by
  let z := s.z
  let v : Fin s.n → Helper := fun i => historyHelper k b z.1 (z.2 i)
  let xs := List.ofFn v
  have hr : ∀ i ∈ xs, readyFree k z.1 b i := by
    intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact history_ready k b z.1 (z.2 j)
  have hl : xs.length = s.n := List.length_ofFn
  have hcnt : statusCount xs true = atCount k (4*b.val) z := by
    unfold statusCount atCount xs
    rw [List.map_ofFn]
    rfl
  have hc : c = min 16 (statusCount xs true) := by
    rw [hcnt]; exact s.count.symm
  let pr := (xs.map (fun i => probability i.keep)).prod
  have inner (x : Ticket) (F : Payout) :
      weight (helperCell k b z) (fun y => F (outcomes k x (4*b.val) y)) = iidValue k x (4*b.val) xs F := by
    rw [iid_vector]
    rfl
  have hprob : probability (jointCell k b s.z) = probability (targetPast k b z.1) * pr := by
    have e1 := weight_const (jointCell k b s.z) 1
    rw [mul_one] at e1
    rw [← e1]
    unfold jointCell
    rw [weight_pair]
    have e2 : (fun x : Ticket => weight (helperCell k b z) (fun _ => (1:ℚ))) = fun _ => pr := by
      funext x
      have := inner x (fun _ => 1)
      rw [this, iid_const, mul_one]
    rw [e2, weight_const]
  have hmain : weight (targetPast k b z.1)
      (fun x => ∑ a, ρ (targetKey b (readWord b x)) a * iidValue k x (4*b.val) xs (P a).pay) ≤
      probability (targetPast k b z.1) *
        (pr * targetMix (targetKey b) (fun w => ∑ a, ρ w a * mixedBook k b (P a) m c w)) := by
    apply target_le b _ (past_stable k b z.1)
    intro x hx
    have hrx := past_all k b z.1 xs hr x hx
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have ha := bookAt k b x xs (P a) m c hrx (hl.symm ▸ hv a) hc
      (by rw [hl, hcap a]; exact s.away)
      (fun hp => by rw [hl, hcap a]; exact s.front (by rwa [← hph a]))
    calc ρ (targetKey b (readWord b x)) a * iidValue k x (4*b.val) xs (P a).pay
        ≤ ρ (targetKey b (readWord b x)) a *
            (pr * mixedBook k b (P a) m c (targetKey b (readWord b x))) :=
          mul_le_mul_of_nonneg_left ha (hρ _ _)
      _ = _ := by ring
  have hleft : weight (jointCell k b s.z)
      (fun y => ∑ a, ρ (targetKey b (readWord b y.1)) a * evaluate k b (P a) y) =
      weight (targetPast k b z.1)
        (fun x => ∑ a, ρ (targetKey b (readWord b x)) a * iidValue k x (4*b.val) xs (P a).pay) := by
    unfold jointCell
    rw [weight_pair]
    congr 1
    funext x
    show weight (helperCell k b z)
      (fun y => ∑ a, ρ (targetKey b (readWord b x)) a * evaluate k b (P a) (x, y)) = _
    rw [weightSum]
    refine sum_congr rfl fun a _ => ?_
    rw [← inner x (P a).pay]
    rfl
  rw [hleft, hprob, mul_assoc]
  exact hmain

/-- Summing terms with nonnegative coefficients, in conditional form. -/
theorem mixed_book_sum {ι : Type} (S : Finset ι) (lam W Pr R : ι → ℚ)
    (hlam : ∀ l, 0 ≤ lam l) (hpos : ∀ l ∈ S, 0 < Pr l) (h : ∀ l ∈ S, W l ≤ Pr l * R l) :
    ∑ l ∈ S, lam l * (W l / Pr l) ≤ ∑ l ∈ S, lam l * R l := by
  refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hlam l)
  rw [div_le_iff₀ (hpos l hl), mul_comm]
  exact h l hl

#print axioms bookAt
#print axioms mixed_book
#print axioms mixed_book_sum

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
