import Uniform2752OrdMixedBook

/-!
# Warm-day plans are valid (mixed book, warm variant)

The note `docs/reduction/Uniform2754WorkerThreeMixed.md` (paragraph after (1)) extends (1) to
the sum of an ordinary term and one term per eligible warm day `h`: set the paid bit `h` and
replace `g` by `g + 2`. Here:

* `warmPlan P h` is `P` with `paid h := true` and `extra := P.extra + 2`;
* `warmFamily P` is a plan family over marks `A × Option (Fin 4)`, ordinary at `none` and warm
  at `some h`;
* `warm_valid` (with `warm_phase` and `warm_capacity`): the warm plan keeps phase and capacity,
  and is `Valid` whenever `P` is. `Plan.Valid` reads only capacity, fees and tail.
* `mixed_book_warm` is `mixed_book` for `warmFamily`, needing only the hypotheses on the base
  plans. Warm fees and eligibility (outside `I`, different from `d`) go in `ρ`, which is
  arbitrary and nonnegative.

Hypotheses, satisfiable together: the same as `mixed_book`, e.g. any `WindowRow.Slots` instance,
base plans `B.plan q v a` with `B.Checked`, and `ρ = 0`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Finset

/-- The warm plan at day `h`: paid bit `h` set, two more companions at exit. -/
def warmPlan (P : Plan) (h : Fin 4) : Plan :=
  { P with paid := Function.update P.paid h true, extra := P.extra + 2 }

/-- Ordinary at `none`, warm at day `h` for `some h`. -/
def warmFamily {A : Type} (P : A → Plan) : A × Option (Fin 4) → Plan
  | (a, none) => P a
  | (a, some h) => warmPlan (P a) h

theorem warm_phase (P : Plan) (h : Fin 4) : (warmPlan P h).phase = P.phase := rfl
theorem warm_capacity (P : Plan) (h : Fin 4) : (warmPlan P h).capacity = P.capacity := rfl
theorem warm_extra (P : Plan) (h : Fin 4) : (warmPlan P h).extra = P.extra + 2 := rfl
theorem warm_paid (P : Plan) (h : Fin 4) : (warmPlan P h).paid h = true := by
  simp [warmPlan]

theorem warm_valid (P : Plan) (h : Fin 4) (n : ℕ) (hv : P.Valid n) : (warmPlan P h).Valid n :=
  ⟨hv.size, hv.fees, hv.nn, hv.mono⟩

theorem warmFamily_phase {A : Type} (P : A → Plan) (p : Phase) (hph : ∀ a, (P a).phase = p) :
    ∀ x, (warmFamily P x).phase = p
  | (a, none) => hph a
  | (a, some _) => hph a

theorem warmFamily_capacity {A : Type} (P : A → Plan) (q : ℕ) (hcap : ∀ a, (P a).capacity = q) :
    ∀ x, (warmFamily P x).capacity = q
  | (a, none) => hcap a
  | (a, some _) => hcap a

theorem warmFamily_valid {A : Type} (P : A → Plan) (n : ℕ) (hv : ∀ a, (P a).Valid n) :
    ∀ x, (warmFamily P x).Valid n
  | (a, none) => hv a
  | (a, some h) => warm_valid (P a) h n (hv a)

/-- The warm variant of (1) for one term: one ordinary and one warm plan per day, for each mark.
Only the base plans need hypotheses. -/
theorem mixed_book_warm {A : Type} [Fintype A] {B : WindowRow} {k : Fin 3} {b : Fin 11}
    {q m c : ℕ} (s : B.Slots k b q m c) (P : A → Plan) (hph : ∀ a, (P a).phase = B.phase)
    (hcap : ∀ a, (P a).capacity = q) (hv : ∀ a, (P a).Valid s.n)
    (ρ : (Days → ℚ) → A × Option (Fin 4) → ℚ) (hρ : ∀ w x, 0 ≤ ρ w x) :
    weight (jointCell k b s.z)
        (fun y => ∑ x, ρ (targetKey b (readWord b y.1)) x * evaluate k b (warmFamily P x) y) ≤
      probability (jointCell k b s.z) *
        targetMix (targetKey b)
          (fun w => ∑ x, ρ w x * mixedBook k b (warmFamily P x) m c w) :=
  mixed_book k b s (warmFamily P) (warmFamily_phase P _ hph) (warmFamily_capacity P q hcap)
    (warmFamily_valid P s.n hv) ρ hρ

#print axioms warm_paid
#print axioms warm_valid
#print axioms warmFamily_valid
#print axioms mixed_book_warm

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
