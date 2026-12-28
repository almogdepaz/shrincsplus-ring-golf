import Uniform2752SheetParam
import Uniform2752OwnerStage

/-!
The owner stage and the strict run budget with the caps as parameters. A `Caps` bundles a valid
sheet with the 2,752 digest fields, the owner fees, the owner overhead (FS build and fixed calls),
the largest owner work, the failure tail, and the row links between them. Re-pricing at new caps
is a new `Caps` value: the links are checked by `decide +kernel` at the instance.

* `Caps`, `Caps.row`: the data and the row exponents.
* `Caps.owner_stage`, `Caps.owner_fresh`, `Caps.owner_repeat`: the owner stage over any physical
  count `B` and work `W` within the caps (`OwnerStage`'s statements, generic).
* `Caps.Plan.StartG`, `Caps.Plan.RepeatG`, `Caps.Plan.assemble`, `Caps.remaining`: the run budget
  `R * run ≤ R^(BUDGET_SIGN - a₀)`.
* `strictCaps`: the present 2,752 strict instance (`strict2752`, fees `31132/34612/45472`, overhead
  `cost (fixed w) + 97`, work cap `cost (search w) + 722181 + secondCap w`, tail `sibC 0`), with
  `strictCaps_remaining`: `R^3349798`.
-/
set_option autoImplicit false

namespace Uniform2752.CapsStage
open Uniform2754.Calls (R rate_one Width cost fixed search)
open Uniform2752.Service.TariffRerun (Sheet)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752 strict2752_check first_row)
open Uniform2752.DigestStep (Plan mode)
open Uniform2752.SheetParam (Digest z_nonneg Sr_nonneg digest_strict)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
set_option maxHeartbeats 800000

/-- The exponent of row `i` of a sheet. -/
def rowOf (S : Sheet) (i : ℕ) : ℕ := (S.ws.getD i (0,0,0,1,0)).1

/-- **The caps of a signing sheet.** -/
structure Caps where
  S : Sheet
  valid : S.Valid
  digest : Digest S
  fee : Width → ℕ
  overhead : Width → ℕ
  work : Width → ℕ
  tail : ℕ
  links : ∀ w : Width,
    overhead w + fee w = rowOf S w.row ∧
    overhead w + work w ≤ rowOf S w.row + rowOf S 8 ∧
    overhead w + work w ≤ rowOf S 15 + rowOf S 8 ∧
    tail = rowOf S 12 ∧ w.row < 16

namespace Caps
variable (C : Caps)

theorem row_bound (i : ℕ) (hi : i < 16) : R ^ rowOf C.S i ≤ (C.S.z i : ℝ) :=
  Sheet.row_bound C.valid i hi

theorem zr_nonneg (i : ℕ) (hi : i < 16) : 0 ≤ (C.S.z i : ℝ) := by
  exact_mod_cast z_nonneg C.valid hi

/-- The fresh stages above the owner visit. -/
def upper (u : ℚ) : ℚ :=
  C.S.Sr 1 * C.S.zT 0 * (C.S.Sr 2 * C.S.zT 1 * (C.S.Sr 3 * C.S.zT 2 * C.S.zT 3 + C.S.f 3 * u) +
    C.S.f 2 * u) + C.S.f 1 * u

theorem fresh_eq (u : ℚ) : C.S.fresh u = C.S.Sr 0 * C.upper u + C.S.f 0 * u := by
  unfold Sheet.fresh upper; ring

/-- What an old attempt pays after its visit. -/
def afterOld (u : ℚ) : ℚ :=
  C.S.zC 1 * (C.S.Sr 2 * C.S.zT 1 * (C.S.Sr 3 * C.S.zT 2 * C.S.zT 3 + C.S.f 3 * u) + C.S.f 2 * u +
    C.S.sib 1 * u) + C.S.sib 0 * u

theorem reused_eq (u : ℚ) : C.S.reused u = C.S.zC 0 * C.afterOld u := by
  unfold Sheet.reused afterOld; ring

/-- **The owner stage** over a physical count `B` and an owner work `W` within the caps. -/
theorem owner_stage {Ω : Type} [Fintype Ω] (B W : Ω → ℕ) (f : Ω → Bool) (w₀ : Width)
    {s u : ℝ}
    (hp : ∀ a, B a ≤ C.overhead w₀ + W a)
    (hc : ∀ a, C.overhead w₀ + W a ≤ rowOf C.S w₀.row + rowOf C.S 8)
    (hm : (𝔼 a, R ^ W a) ≤ (C.S.Sr 0 : ℝ) * R ^ C.fee w₀)
    (hf : (𝔼 a, if f a then (1 : ℝ) else 0) ≤ (C.S.rate 0 : ℝ))
    (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (𝔼 a, if f a then R ^ (B a + C.tail) * u else R ^ B a * s) ≤
      (C.S.z w₀.row : ℝ) * ((C.S.Sr 0 : ℝ) * s + (C.S.f 0 : ℝ) * u) := by
  obtain ⟨e,_,_,k,hi⟩ := C.links w₀
  have r : 0 ≤ R := zero_le_one.trans rate_one
  let M := rowOf C.S w₀.row + rowOf C.S 8 + rowOf C.S 12
  have hard_le : R ^ M ≤ (C.S.z w₀.row : ℝ) * (C.S.zC 0 : ℝ) * (C.S.sib 0 : ℝ) := by
    unfold M
    rw [pow_add,pow_add]
    have zw := C.row_bound w₀.row hi
    have t := mul_le_mul zw (C.row_bound 8 (by decide)) (pow_nonneg r _)
      ((pow_nonneg r _).trans zw)
    exact mul_le_mul t (C.row_bound 12 (by decide)) (pow_nonneg r _)
      ((mul_nonneg (pow_nonneg r _) (pow_nonneg r _)).trans t)
  have pf : 0 ≤ (C.S.rate 0 : ℝ) := by
    refine le_trans ?_ hf
    exact Finset.expect_nonneg fun a _ => by split <;> simp
  have loss := (mul_le_mul_of_nonneg_left hf (pow_nonneg r M)).trans
    (mul_le_mul_of_nonneg_right hard_le pf)
  have sr : 0 ≤ (C.S.Sr 0 : ℝ) := by exact_mod_cast Sr_nonneg (S := C.S) 0
  have gain : (𝔼 a, R ^ (C.overhead w₀ + W a)) ≤ (C.S.Sr 0 : ℝ) * (C.S.z w₀.row : ℝ) := by
    calc
      _ = R ^ C.overhead w₀ * (𝔼 a, R ^ W a) := by simp only [pow_add, mul_expect]
      _ ≤ R ^ C.overhead w₀ * ((C.S.Sr 0 : ℝ) * R ^ C.fee w₀) :=
        mul_le_mul_of_nonneg_left hm (pow_nonneg r _)
      _ ≤ _ := by
        rw [mul_left_comm,←pow_add,e]
        exact mul_le_mul_of_nonneg_left (C.row_bound _ hi) sr
  refine le_trans ?_ (show _ ≤ (C.S.z w₀.row : ℝ) * ((C.S.Sr 0 : ℝ) * s + (C.S.f 0 : ℝ) * u) from
    (add_le_add (mul_le_mul_of_nonneg_right gain hs) (mul_le_mul_of_nonneg_right loss hu)).trans
      (le_of_eq (by unfold Sheet.f; push_cast; ring)))
  rw [mul_expect,expect_mul,expect_mul,←expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : f a
  · simp only [h,if_true,mul_one]
    have t : B a + C.tail ≤ M := by
      unfold M
      have := hp a
      have := hc a
      omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one t) hu).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg r _) hs))
  · simp only [h,Bool.false_eq_true,if_false,mul_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one (hp a)) hs

theorem owner_fresh {Ω : Type} [Fintype Ω] (B W : Ω → ℕ) (f : Ω → Bool) (w₀ : Width)
    {s : ℝ} {u : ℚ}
    (hp : ∀ a, B a ≤ C.overhead w₀ + W a)
    (hc : ∀ a, C.overhead w₀ + W a ≤ rowOf C.S w₀.row + rowOf C.S 8)
    (hm : (𝔼 a, R ^ W a) ≤ (C.S.Sr 0 : ℝ) * R ^ C.fee w₀)
    (hf : (𝔼 a, if f a then (1 : ℝ) else 0) ≤ (C.S.rate 0 : ℝ))
    (hs : 0 ≤ s) (hsu : s ≤ (C.upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 a, if f a then R ^ (B a + C.tail) * u else R ^ B a * s) ≤
      ((C.S.z w₀.row * C.S.fresh u : ℚ) : ℝ) := by
  have hi : w₀.row < 16 := (C.links w₀).2.2.2.2
  have sr : 0 ≤ (C.S.Sr 0 : ℝ) := by exact_mod_cast Sr_nonneg (S := C.S) 0
  refine (C.owner_stage B W f w₀ hp hc hm hf hs (by exact_mod_cast hu : 0 ≤ (u : ℝ))).trans ?_
  rw [C.fresh_eq]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hsu sr) le_rfl) (C.zr_nonneg _ hi)

theorem owner_repeat {B : ℕ} (hB : B ≤ rowOf C.S 15 + rowOf C.S 8) :
    R ^ B ≤ (C.S.z 15 : ℝ) * (C.S.zC 0 : ℝ) := by
  refine (pow_le_pow_right₀ rate_one hB).trans ?_
  rw [pow_add]
  have r := zero_le_one.trans rate_one
  exact mul_le_mul (C.row_bound 15 (by decide)) (C.row_bound 8 (by decide))
    (pow_nonneg r _) ((pow_nonneg r _).trans (C.row_bound 15 (by decide)))

/-! ### The run budget -/

section plan
open Uniform2754.Calls.Wire (Table)
variable {H Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Plan H (Table × Ω))

def perTable (a : BitVec 256) (u : ℚ) (t : Table) :=
  𝔼 y, (p.play a (t,y)).pay (fun _ => u)

/-- A fresh attempt: per table, a stage with physical calls `B t`, work `W t`, failure `f t`. -/
def Plan.StartG (a : BitVec 256) (w : Width) (u : ℚ) :=
  ∃ (B W : Table → ℕ) (f : Table → Bool) (s : ℝ),
    (∀ t, B t ≤ C.overhead w + W t) ∧ (∀ t, C.overhead w + W t ≤ rowOf C.S w.row + rowOf C.S 8) ∧
    (𝔼 t, R ^ W t) ≤ (C.S.Sr 0 : ℝ) * R ^ C.fee w ∧
    (𝔼 t, if f t then (1 : ℝ) else 0) ≤ (C.S.rate 0 : ℝ) ∧
    0 ≤ s ∧ s ≤ (C.upper u : ℝ) ∧
    ∀ t, perTable p a u t ≤ if f t then R ^ (B t + C.tail) * u else R ^ B t * s

/-- An old attempt: a physical count within the repeat rows per table, then `afterOld u`. -/
def Plan.RepeatG (a : BitVec 256) (u : ℚ) :=
  ∃ B : Table → ℕ, (∀ t, B t ≤ rowOf C.S 15 + rowOf C.S 8) ∧
    ∀ t, perTable p a u t ≤ R ^ B t * (C.afterOld u : ℝ)

omit [Nonempty Ω] in
theorem Plan.start_le {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u)
    (b : Plan.StartG C p a w u) : p.cost u a ≤ ((C.S.z w.row * C.S.fresh u : ℚ) : ℝ) := by
  obtain ⟨B,W,f,s,hp,hc,hm,hf,hs,hsu,h⟩ := b
  rw [Plan.cost,ex_prod]
  exact (ex_le_ex (fun t => h t)).trans (C.owner_fresh B W f w hp hc hm hf hs hsu hu)

omit [Nonempty Ω] in
theorem Plan.repeat_le {a : BitVec 256} {u : ℚ} (hu : 0 ≤ C.afterOld u)
    (b : Plan.RepeatG C p a u) : p.cost u a ≤ ((C.S.z 15 * C.S.reused u : ℚ) : ℝ) := by
  obtain ⟨B,hB,h⟩ := b
  rw [Plan.cost,ex_prod]
  refine ex_le_const fun t => (h t).trans ?_
  have g := mul_le_mul_of_nonneg_right (C.owner_repeat (hB t)) (Rat.cast_nonneg.mpr hu)
  rw [C.reused_eq,←mul_assoc,Rat.cast_mul,Rat.cast_mul]
  exact g

theorem afterOld_nonneg {u : ℚ} (hu : 0 ≤ u) : 0 ≤ C.afterOld u := by
  have hS := C.valid
  have z5 := z_nonneg hS (i:=5) (by decide)
  have z6 := z_nonneg hS (i:=6) (by decide); have z7 := z_nonneg hS (i:=7) (by decide)
  have z9 := z_nonneg hS (i:=9) (by decide)
  have z10 := z_nonneg hS (i:=10) (by decide); have z11 := z_nonneg hS (i:=11) (by decide)
  have z12 := z_nonneg hS (i:=12) (by decide); have z13 := z_nonneg hS (i:=13) (by decide)
  have z14 := z_nonneg hS (i:=14) (by decide)
  have s2 := Sr_nonneg (S:=C.S) 2; have s3 := Sr_nonneg (S:=C.S) 3
  have r2 := Uniform2752.SheetParam.rate_nonneg (S:=C.S) 2
  have r3 := Uniform2752.SheetParam.rate_nonneg (S:=C.S) 3
  simp only [afterOld, Sheet.f, Sheet.sib, Sheet.zT, Sheet.zC]
  norm_num only
  apply_rules [add_nonneg, mul_nonneg, zero_le_one]

theorem Plan.assemble {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (hf : ∀ a w, mode p.mark p.past a = .fresh w → Plan.StartG C p a w (C.S.Uq (j+1)))
    (ho : ∀ a, mode p.mark p.past a = .old → Plan.RepeatG C p a (C.S.Uq (j+1))) :
    C.S.Law p.frame j := by
  have hu : 0 ≤ C.S.Uq (j+1) := Uniform2752.SheetParam.Uq_nonneg C.valid (by omega)
  exact Uniform2752.SheetParam.Plan.lawOf p C.valid C.digest hj len
    ⟨fun a w e => Plan.start_le C p hu (hf a w e),
     fun a e => Plan.repeat_le C p (C.afterOld_nonneg hu) (ho a e)⟩

#print axioms Plan.assemble
end plan

/-- **The run budget at any caps.** -/
theorem remaining {H Ω : Type} [Fintype Ω] [Nonempty Ω]
    (plans : ℕ → ℕ → H → Plan H (Uniform2754.Calls.Wire.Table × Ω))
    (len : ∀ n j h, (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      Plan.StartG C (plans n j h) a w (C.S.Uq (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      Plan.RepeatG C (plans n j h) a (C.S.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (Alt131.BUDGET_SIGN - rowOf C.S 0) :=
  Sheet.remaining C.valid _
    (fun n j h hj => Plan.assemble C (plans n j h) hj (len n j h) (hf n j h hj) (ho n j h hj)) n h

end Caps

/-! ### The present strict instance -/

open Uniform2752.StrictCalls (fee overhead)
open Uniform2752.OwnerStage (secondCap)

/-- **The 2,752 strict caps.** -/
def strictCaps : Caps where
  S := strict2752
  valid := Sheet.check_sound _ strict2752_check
  digest := digest_strict
  fee := fee
  overhead := overhead
  work w := cost (search w) + 722181 + secondCap w
  tail := Alt131.sibC 0
  links w := by cases w <;> decide +kernel

theorem strictCaps_S : strictCaps.S = strict2752 := rfl

theorem strictCaps_remaining {H Ω : Type} [Fintype Ω] [Nonempty Ω]
    (plans : ℕ → ℕ → H → Plan H (Uniform2754.Calls.Wire.Table × Ω))
    (len : ∀ n j h, (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      Caps.Plan.StartG strictCaps (plans n j h) a w (strictCaps.S.Uq (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      Caps.Plan.RepeatG strictCaps (plans n j h) a (strictCaps.S.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (3349798:ℕ) := by
  have g := strictCaps.remaining plans len hf ho n h
  rwa [show Alt131.BUDGET_SIGN - rowOf strictCaps.S 0 = 3349798 from first_row] at g

#print axioms Caps.owner_stage
#print axioms Caps.owner_fresh
#print axioms Caps.owner_repeat
#print axioms Caps.remaining
#print axioms strictCaps
#print axioms strictCaps_remaining

end
end Uniform2752.CapsStage
