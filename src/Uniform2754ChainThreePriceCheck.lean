import Uniform2754ChainThreeQuotient
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **PriceCheck**, evaluator part
(`docs/reduction/ThreeGridLeanPlan.md`, "Suffix and numerical proofs"). It is the Lean form of
`reference` and `roll` in `docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py`.
The integer quotient lemmas are in `Uniform2754ChainThreeQuotient`.

Data, as in the script:
* a table: entries `((i,a,b,c,d), price)` with `price : ℕ`;
* a supply: for each `i`, entries `((k,fresh,m,e,r), mass)` with `mass : ℚ`.

`refAt H T S key` is the script's rational `reference` sum at one output state, before its ceiling.
For each table entry it sums over choices `j ≤ b`, `u ≤ c`, `v ≤ d` from B, C, D and over each supply
entry. Put `h = j+u+v` and `t = h-r`. A term is kept when
`0 ≤ t ≤ k+fresh-i` and the state `(k, fresh+e, m-e+a, b-j, c+d-u-v)` equals `key` with degree at
most `H` (the degree truncation). Its value is
`price·h!·C(b,j)·C(c,u)·C(d,v)/3^v · mass · C(k+fresh-i,t)/512^t · 3^dd/2^(2dd+rest)`, with
`(dd,rest) = powers t fresh r v` (the script's `factor`).

`rollAt` is the integer evaluator of `roll`, with denominator `den = scale·3^H·2^(11H)` and shift
`11H-9t-2dd-rest`. Each mass becomes `w = num·(scale/den)`.
* `termEq`: each integer term is exactly `den` times the rational term. `rollExponent` (Quotient)
  makes the shift a natural number, `v ≤ H` makes `3^(H-v)` exact, and `den(mass) ∣ scale` makes
  `w = mass·scale`.
* `rollEq`: `rollAt = den · refAt`.
* `accepted_ge` and `rollOut_eq`: the accepted quotient `rollOut = ceilDiv rollAt den` satisfies
  `refAt ≤ rollOut`, and equals `⌈refAt⌉₊`. This is the script's assertion `roll == reference`
  (checked there at H = 5), for every `H` and every table and supply meeting the hypotheses.
* Sparse omissions: zero entries and terms with no matching key contribute 0 on both sides by
  definition. The script's grouping (`shift_rows`, the `by` index, the `break` on size) only
  reorders this sum. The degree test `size > left` is the same truncation as `sum(state) ≤ H`.

Hypotheses: `d ≤ H` on table entries (the script's `3**(H-v)` is an integer only then), and
`0 ≤ mass` with `mass.den ∣ scale` on supply entries (the script's `assert w >= 0` and its `lcm`).
They hold for the script's data, so they are jointly satisfiable.

Supply entries with `e > m` would give a negative state component in the script. Here `e ≤ m` is
part of the term condition. The script asserts nothing about it, so it was checked on the script's
own supplies (`suffix` for rows 0, 3, 6 and 10, 962,525 supply entries passed to `roll`): no entry
has `e > m`, no table entry has `d > H`, and no mass is negative.
-/

namespace Uniform2754.ChainThree.PriceCheck
open Uniform2754.ChainThree.Quotient

abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Table := List (Key × ℕ)
abbrev Supply := ℕ → List (Key × ℚ)

/-- The script's `factor t fresh returned v = 3^d / 2^(2d+rest)`. -/
def fac (t fresh r v : ℕ) : ℚ :=
  (3:ℚ)^(powers t fresh r v).1 / 2^(2*(powers t fresh r v).1 + (powers t fresh r v).2)

/-- The term condition: range of `t`, consistent supply entry, the output key, the degree cap. -/
def cond (H i a b c d k fresh m e r j u v : ℕ) (key : Key) : Prop :=
  r ≤ j+u+v ∧ j+u+v-r ≤ k+fresh-i ∧ i ≤ k+fresh ∧ e ≤ m ∧
    (k,fresh+e,m-e+a,b-j,c+d-u-v) = key ∧ k+(fresh+e)+(m-e+a)+(b-j)+(c+d-u-v) ≤ H

instance (H i a b c d k fresh m e r j u v : ℕ) (key : Key) :
    Decidable (cond H i a b c d k fresh m e r j u v key) := by
  unfold cond; infer_instance

def refTerm (H i a b c d price k fresh m e r : ℕ) (mass : ℚ) (j u v : ℕ) (key : Key) : ℚ :=
  if cond H i a b c d k fresh m e r j u v key then
    ((price * (j+u+v).factorial * b.choose j * c.choose u * d.choose v : ℕ) : ℚ) / 3^v * mass *
      (((k+fresh-i).choose (j+u+v-r) : ℕ) / 512^(j+u+v-r)) * fac (j+u+v-r) fresh r v
  else 0

def weight (scale : ℕ) (mass : ℚ) : ℕ := mass.num.toNat * (scale / mass.den)

def intTerm (H scale i a b c d price k fresh m e r : ℕ) (mass : ℚ) (j u v : ℕ) (key : Key) : ℕ :=
  if cond H i a b c d k fresh m e r j u v key then
    let t := j+u+v-r
    let p := powers t fresh r v
    weight scale mass * (k+fresh-i).choose t * 3^p.1 * 2^(11*H - (9*t + 2*p.1 + p.2)) *
      (price * c.choose u * d.choose v * 3^(H-v) * (j+u+v).factorial * b.choose j)
  else 0

/-- The rational reference sum at one output state. -/
def refAt (H : ℕ) (T : Table) (S : Supply) (key : Key) : ℚ :=
  (T.map fun ((i,a,b,c,d),price) =>
    ((List.range (b+1)).map fun j => ((List.range (c+1)).map fun u =>
      ((List.range (d+1)).map fun v =>
        ((S i).map fun ((k,fresh,m,e,r),mass) =>
          refTerm H i a b c d price k fresh m e r mass j u v key).sum).sum).sum).sum).sum

/-- The integer evaluator at one output state. -/
def rollAt (H scale : ℕ) (T : Table) (S : Supply) (key : Key) : ℕ :=
  (T.map fun ((i,a,b,c,d),price) =>
    ((List.range (b+1)).map fun j => ((List.range (c+1)).map fun u =>
      ((List.range (d+1)).map fun v =>
        ((S i).map fun ((k,fresh,m,e,r),mass) =>
          intTerm H scale i a b c d price k fresh m e r mass j u v key).sum).sum).sum).sum).sum

def den (H scale : ℕ) : ℕ := scale * 3^H * 2^(11*H)

/-- The accepted quotient, the script's `(val + den - 1) // den`. -/
def rollOut (H scale : ℕ) (T : Table) (S : Supply) (key : Key) : ℕ :=
  ceilDiv (rollAt H scale T S key) (den H scale)

theorem weightEq {scale : ℕ} {mass : ℚ} (nn : 0 ≤ mass) (dv : mass.den ∣ scale) :
    (weight scale mass : ℚ) = mass * scale := by
  unfold weight
  obtain ⟨q,hq⟩ := dv
  have hd : 0 < mass.den := mass.den_pos
  rw [hq,Nat.mul_div_cancel_left q hd]
  have e : ((mass.num.toNat : ℕ) : ℚ) = (mass.num : ℚ) := by
    rw [show ((mass.num.toNat : ℕ) : ℚ) = ((mass.num.toNat : ℤ) : ℚ) by push_cast; rfl,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)]
  push_cast
  rw [e]
  have m : (mass.num : ℚ) = mass * mass.den := by
    rw [Rat.mul_den_eq_num]
  rw [m]
  ring

/-- Each integer term is `den` times the rational term. -/
theorem termEq {H scale i a b c d price k fresh m e r j u v : ℕ} {mass : ℚ} {key : Key}
    (hv : v ≤ d) (hd : d ≤ H) (nn : 0 ≤ mass) (dv : mass.den ∣ scale) :
    (intTerm H scale i a b c d price k fresh m e r mass j u v key : ℚ) =
      den H scale * refTerm H i a b c d price k fresh m e r mass j u v key := by
  unfold intTerm refTerm
  split
  · next hc =>
    obtain ⟨h1,h2,h3,h4,_,h6⟩ := hc
    have ht : j+u+v-r ≤ H := by omega
    have ex := rollExponent (a:=fresh) (show v ≤ (j+u+v-r) + r by omega) ht
    set t := j+u+v-r
    set p := powers t fresh r v
    have hN : 11*H = (11*H - (9*t + 2*p.1 + p.2)) + 9*t + (2*p.1 + p.2) := by omega
    have hH : H = (H - v) + v := by omega
    unfold den fac
    push_cast
    rw [weightEq nn dv]
    have q : (512:ℚ)^t = 2^(9*t) := by rw [pow_mul]; norm_num
    rw [q]
    conv_rhs => rw [hN,hH,pow_add,pow_add,pow_add]
    rw [← hH]
    field_simp
    ring
  · simp

theorem sumScale {α : Type} (L : List α) (f g : α → ℚ) (D : ℚ) (h : ∀ x ∈ L, f x = D * g x) :
    (L.map f).sum = D * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [h x (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),mul_add]

theorem sumScaleN {α : Type} (L : List α) (f : α → ℕ) (g : α → ℚ) (D : ℚ)
    (h : ∀ x ∈ L, (f x : ℚ) = D * g x) :
    ((L.map f).sum : ℚ) = D * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    push_cast
    rw [h x (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),mul_add]

/-- The integer evaluator is exactly `den` times the reference sum. -/
theorem rollEq {H scale : ℕ} {T : Table} {S : Supply} (key : Key)
    (tb : ∀ x ∈ T, x.1.2.2.2.2 ≤ H)
    (sb : ∀ i, ∀ y ∈ S i, 0 ≤ y.2 ∧ y.2.den ∣ scale) :
    (rollAt H scale T S key : ℚ) = den H scale * refAt H T S key := by
  unfold rollAt refAt
  apply sumScaleN
  rintro ⟨⟨i,a,b,c,d⟩,price⟩ hx
  have hd : d ≤ H := tb _ hx
  apply sumScaleN; intro j _
  apply sumScaleN; intro u _
  apply sumScaleN; intro v hv
  have hv' : v ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hv)
  apply sumScaleN
  rintro ⟨⟨k,fresh,m,e,r⟩,mass⟩ hy
  obtain ⟨nn,dv⟩ := sb i _ hy
  exact termEq hv' hd nn dv

theorem denPos {H scale : ℕ} (hs : 0 < scale) : 0 < den H scale := by
  unfold den; positivity

/-- Every accepted quotient bounds the reference sum. -/
theorem accepted_ge {H scale : ℕ} {T : Table} {S : Supply} (key : Key) (hs : 0 < scale)
    (tb : ∀ x ∈ T, x.1.2.2.2.2 ≤ H)
    (sb : ∀ i, ∀ y ∈ S i, 0 ≤ y.2 ∧ y.2.den ∣ scale) :
    refAt H T S key ≤ rollOut H scale T S key := by
  have dp := denPos (H:=H) hs
  have e := rollEq key tb sb
  have q : refAt H T S key = (rollAt H scale T S key : ℚ) / den H scale := by
    rw [e]; field_simp
  rw [q]
  exact div_le_ceilDiv dp

/-- The accepted quotient is the ceiling of the reference sum (the script's `roll == reference`). -/
theorem rollOut_eq {H scale : ℕ} {T : Table} {S : Supply} (key : Key) (hs : 0 < scale)
    (tb : ∀ x ∈ T, x.1.2.2.2.2 ≤ H)
    (sb : ∀ i, ∀ y ∈ S i, 0 ≤ y.2 ∧ y.2.den ∣ scale) :
    rollOut H scale T S key = ⌈refAt H T S key⌉₊ := by
  have dp := denPos (H:=H) hs
  have e := rollEq key tb sb
  apply le_antisymm
  · apply ceilDiv_le_of_mul dp
    have h1 : (rollAt H scale T S key : ℚ) ≤ ⌈refAt H T S key⌉₊ * den H scale := by
      rw [e,mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    exact_mod_cast h1
  · exact Nat.ceil_le.mpr (accepted_ge key hs tb sb)

end Uniform2754.ChainThree.PriceCheck

#print axioms Uniform2754.ChainThree.PriceCheck.weightEq
#print axioms Uniform2754.ChainThree.PriceCheck.termEq
#print axioms Uniform2754.ChainThree.PriceCheck.sumScale
#print axioms Uniform2754.ChainThree.PriceCheck.sumScaleN
#print axioms Uniform2754.ChainThree.PriceCheck.rollEq
#print axioms Uniform2754.ChainThree.PriceCheck.accepted_ge
#print axioms Uniform2754.ChainThree.PriceCheck.rollOut_eq
