import Uniform2754ChainThreePriceCheck

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **PriceSound**, mesh part
(`docs/reduction/ThreeGridLeanPlan.md`, "Suffix and numerical proofs": "Lift the step comparison to
suffix and prefix tables on the mesh S=2^240"). The roll loop of `suffix` in
`docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py` replaces the table at each cut by the
rounded-up step. This module proves that the rounded tables dominate the exact iterates.

* `dominate`: let `F n` be monotone exact steps and `G n` computed steps with `F n f ≤ G n f`.
  If each table `t (n+1)` is accepted for `G n (t n)` (`G n (t n) k ≤ t (n+1) k`) and
  `e 0 ≤ t 0`, then `e n ≤ t n` for every `n` and key. With `G = F` this covers exact steps.
* `meshUp'` and `mesh_accepted`: the mesh rounding `⌈x·S⌉₊/S` is accepted. `dominateMesh` is
  `dominate` for the script's mesh tables (`S = 2^240` in the scripts, any `S > 0` here).
* Reference sum in rational prices: `coef` is the price-one term, so `refTerm = price · coef`
  (`refTerm_eq`). `refQ` is the reference sum for a table with rational prices, and
  `refAt T = refQ (cast T)` (`refAt_eq`). `refQ_mono` makes it monotone in the prices (same keys,
  pointwise `≤`, masses `≥ 0`), and `coef_nn` gives the nonnegativity this needs.
* `rollDominates`: an exact table with rational prices below an integer table (same keys) gives a
  reference sum at most the accepted quotient `rollOut` of the integer table. This is one roll
  step of `suffix` against the exact operator.

Hypotheses are monotonicity and acceptance (satisfied by `G = F`, `t = e`), and the PriceCheck
domain hypotheses. They are jointly satisfiable.
-/

namespace Uniform2754.ChainThree.PriceSound
open Uniform2754.ChainThree.Quotient Uniform2754.ChainThree.PriceCheck

variable {K : Type}

/-- A monotone step on tables. -/
def Mono (F : (K → ℚ) → (K → ℚ)) : Prop := ∀ f g : K → ℚ, (∀ k, f k ≤ g k) → ∀ k, F f k ≤ F g k

/-- Rounded tables dominate the exact iterates. -/
theorem dominate (F G : ℕ → (K → ℚ) → (K → ℚ)) (e t : ℕ → K → ℚ)
    (mono : ∀ n, Mono (F n)) (le : ∀ n f k, F n f k ≤ G n f k)
    (exact : ∀ n, e (n+1) = F n (e n)) (accept : ∀ n k, G n (t n) k ≤ t (n+1) k)
    (start : ∀ k, e 0 k ≤ t 0 k) : ∀ n k, e n k ≤ t n k := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    intro k
    rw [exact n]
    exact ((mono n _ _ ih k).trans (le n _ k)).trans (accept n k)

/-- The mesh rounding. -/
def mesh (S : ℕ) (x : ℚ) : ℚ := (⌈x * S⌉₊ : ℚ) / S

theorem mesh_accepted {S : ℕ} (hS : 0 < S) (x : ℚ) : x ≤ mesh S x := meshUp hS x

theorem dominateMesh {S : ℕ} (hS : 0 < S) (F G : ℕ → (K → ℚ) → (K → ℚ)) (e t : ℕ → K → ℚ)
    (mono : ∀ n, Mono (F n)) (le : ∀ n f k, F n f k ≤ G n f k)
    (exact : ∀ n, e (n+1) = F n (e n)) (rounded : ∀ n k, t (n+1) k = mesh S (G n (t n) k))
    (start : ∀ k, e 0 k ≤ t 0 k) : ∀ n k, e n k ≤ t n k :=
  dominate F G e t mono le exact (fun n k => (rounded n k).symm ▸ mesh_accepted hS _) start

#print axioms dominate
#print axioms mesh_accepted
#print axioms dominateMesh

/-! ### The reference sum in rational prices -/

/-- The price-one coefficient of a reference term. -/
def coef (H i a b c d k fresh m e r : ℕ) (mass : ℚ) (j u v : ℕ) (key : Key) : ℚ :=
  refTerm H i a b c d 1 k fresh m e r mass j u v key

theorem refTerm_eq (H i a b c d price k fresh m e r : ℕ) (mass : ℚ) (j u v : ℕ) (key : Key) :
    refTerm H i a b c d price k fresh m e r mass j u v key =
      (price : ℚ) * coef H i a b c d k fresh m e r mass j u v key := by
  unfold coef refTerm
  split
  · push_cast; ring
  · simp

theorem coef_nn {H i a b c d k fresh m e r : ℕ} {mass : ℚ} {j u v : ℕ} {key : Key}
    (nn : 0 ≤ mass) : 0 ≤ coef H i a b c d k fresh m e r mass j u v key := by
  unfold coef refTerm fac
  split
  · positivity
  · exact le_rfl

/-- The reference sum for a table with rational prices. -/
def refQ (H : ℕ) (T : List (Key × ℚ)) (S : Supply) (key : Key) : ℚ :=
  (T.map fun ((i,a,b,c,d),price) =>
    ((List.range (b+1)).map fun j => ((List.range (c+1)).map fun u =>
      ((List.range (d+1)).map fun v =>
        ((S i).map fun ((k,fresh,m,e,r),mass) =>
          price * coef H i a b c d k fresh m e r mass j u v key).sum).sum).sum).sum).sum

def castTable (T : Table) : List (Key × ℚ) := T.map fun x => (x.1,(x.2 : ℚ))

theorem refAt_eq (H : ℕ) (T : Table) (S : Supply) (key : Key) :
    refAt H T S key = refQ H (castTable T) S key := by
  unfold refAt refQ castTable
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨⟨i,a,b,c,d⟩,price⟩ _
  simp only [Function.comp_apply,refTerm_eq]

theorem sum_mono {α : Type} (L : List α) (f g : α → ℚ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Monotone in the prices: same keys, pointwise smaller prices, nonnegative masses. -/
theorem refQ_mono (H : ℕ) {T T' : List (Key × ℚ)} {S : Supply} (key : Key)
    (same : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2) T T')
    (sb : ∀ i, ∀ y ∈ S i, 0 ≤ y.2) :
    refQ H T S key ≤ refQ H T' S key := by
  unfold refQ
  induction same with
  | nil => exact le_rfl
  | @cons x y xs ys hxy _ ih =>
    simp only [List.map_cons,List.sum_cons]
    refine add_le_add ?_ ih
    obtain ⟨⟨i,a,b,c,d⟩,p⟩ := x
    obtain ⟨⟨i',a',b',c',d'⟩,p'⟩ := y
    obtain ⟨hk,hp⟩ := hxy
    simp only [Prod.mk.injEq] at hk
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hk
    dsimp only
    apply sum_mono; intro j _
    apply sum_mono; intro u _
    apply sum_mono; intro v _
    apply sum_mono
    rintro ⟨⟨k,fresh,m,e,r⟩,mass⟩ hy
    exact mul_le_mul_of_nonneg_right hp (coef_nn (sb i _ hy))

/-- One roll step against the exact operator: an exact table below an integer table has its
reference sum below the accepted quotient. -/
theorem rollDominates {H scale : ℕ} {E : List (Key × ℚ)} {T : Table} {S : Supply} (key : Key)
    (hs : 0 < scale) (below : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2) E (castTable T))
    (tb : ∀ x ∈ T, x.1.2.2.2.2 ≤ H)
    (sb : ∀ i, ∀ y ∈ S i, 0 ≤ y.2 ∧ y.2.den ∣ scale) :
    refQ H E S key ≤ rollOut H scale T S key := by
  refine (refQ_mono H key below (fun i y hy => (sb i y hy).1)).trans ?_
  rw [← refAt_eq]
  exact accepted_ge key hs tb sb

#print axioms refTerm_eq
#print axioms coef_nn
#print axioms refAt_eq
#print axioms refQ_mono
#print axioms rollDominates

end Uniform2754.ChainThree.PriceSound
