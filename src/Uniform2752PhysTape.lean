import Uniform2752PhysSheet
import Uniform2754ChainServiceSaltMachineNewRetry

/-!
The actual-tape run budget for a physical sheet: the resampling layer of
`Uniform2754ChainServiceSaltMachineNewRetry` (`Access`, `Moves`, `Prefix`, `conditioned`, `descend`,
`bill`) with `Phys.Law` in place of the 2,754 tariff law (`FSOwnerImage2752.md` §5: "apply the
resampling identity on each actual prefix cell").

* `Paid P a step`: at every live prefix weight `W`, `R·𝔼[W·frozen] ≤ 𝔼[W]·Uq j`.
* `resample`: `Paid` from a measure-preserving refresh of the unlocked part that stays free, with
  `P.Law` for the refreshed frames at every ready tape.
* `estimate`, `upper`: `𝔼[bill] ≤ Uq 0` for the actual tape.
* `remaining`: `R·𝔼[bill] ≤ R^(BUDGET_SIGN − a₀)`.
-/
set_option autoImplicit false

namespace Uniform2752.PhysTape
open Alt131 (BUDGET_SIGN)
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame Attempt)
open Uniform2752.PhysSheet (Phys)
open Uniform2753.Service.Tariff.Access (Next Moves Prefix conditioned parts descend bill cell)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {H X Ω : Type} (P : Phys)
variable (a : Uniform2753.Service.Tariff.Access H X) (step : ℕ → ℕ → H → X → Frame H)

def frozen (j : ℕ) (f : Frame H) : ℝ := f.pay (fun _ => (P.Uq j : ℝ)) (fun _ => (P.Uq (j+1) : ℝ))

variable [Fintype X]

def Paid : Prop :=
  ∀ n j h, j < 26 → ∀ W : X → ℝ, a.Prefix (n+1) j h W →
    R * (𝔼 x, W x * frozen P j (step n j h x)) ≤ (𝔼 x, W x) * (P.Uq j : ℝ)

variable {P}

theorem resample [Fintype Ω] [Nonempty Ω] (hP : P.Valid) (refresh : ℕ → ℕ → H → X → Ω → X)
    (preserves : ∀ n j h, j < 26 → ∀ G : X → ℝ, (𝔼 x, 𝔼 o, G (refresh n j h x o)) = 𝔼 x, G x)
    (unlocked : ∀ n j h, j < 26 → ∀ x, a.ready (n+1) j h x → ∀ o,
      a.free (n+1) j h x (refresh n j h x o))
    (law : ∀ n j h, j < 26 → ∀ x, a.ready (n+1) j h x →
      P.Law (fun o => step n j h (refresh n j h x o)) j) : Paid P a step := by
  intro n j h hj W ok
  have mon (x : X) (o : Ω) : W x ≤ W (refresh n j h x o) := by
    by_cases e : W x = 0
    · exact e.trans_le (ok.1 _)
    have c := ok.2 x e
    exact (c.2 _ (unlocked n j h hj x c.1 o)).symm.le
  refine (mul_le_mul_of_nonneg_left (conditioned _ (preserves n j h hj)
    W mon (fun x => frozen P j (step n j h x))) (zero_le_one.trans rate_one)).trans ?_
  rw [mul_expect, expect_mul]
  refine expect_le_expect fun x _ => ?_
  by_cases e : W x = 0
  · simp only [e, zero_mul, mul_zero, le_refl]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((law n j h hj x (ok.2 x e).1).bound hP hj (v := fun _ => (P.Uq j : ℝ))
      (u := fun _ => (P.Uq (j+1) : ℝ)) (fun _ => le_rfl) (fun _ => le_rfl)) (ok.1 x)

omit [Fintype X] in
theorem cont {k : ℕ} (g : H) (G : H → X → ℝ) (W : X → ℝ) (c : ℕ) [Fintype X]
    (ih : (𝔼 x, W x * G g x) ≤ (𝔼 x, W x) * (P.Uq k : ℝ)) :
    (𝔼 x, W x * (R ^ c * G g x)) ≤ 𝔼 x, W x * (R ^ c * (P.Uq k : ℝ)) := by
  simp only [mul_left_comm _ (R ^ c), ← mul_expect, ← expect_mul]
  exact mul_le_mul_of_nonneg_left ih (pow_nonneg (zero_le_one.trans rate_one) _)

theorem estimate (hP : P.Valid) (safe : a.Moves step) (pay : Paid P a step)
    (n j : ℕ) (h : H) (hj : j ≤ 26) (W : X → ℝ) (ok : a.Prefix n j h W) :
    (𝔼 x, W x * bill step n j h x) ≤ (𝔼 x, W x) * (P.Uq j : ℝ) := by
  have base (j : ℕ) (hj : j ≤ 26) (W : X → ℝ) (nn : ∀ x, 0 ≤ W x) :
      (𝔼 x, W x * 1) ≤ (𝔼 x, W x) * (P.Uq j : ℝ) := by
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hP.Uone j hj)
      (expect_nonneg fun x _ => nn x)
  induction n generalizing j h W with
  | zero => exact base j hj W ok.1
  | succ n ih =>
    by_cases lt : j < 26
    · simp only [bill, if_pos lt, mul_left_comm _ R, ← mul_expect]
      refine le_trans ?_ (pay n j h lt W ok)
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans rate_one)
      let t := step n j h
      let G (f : Frame H) (x : X) :=
        f.pay (fun g => bill step n j g x) (fun g => bill step n (j+1) g x)
      change (𝔼 x, W x * G (t x) x) ≤ 𝔼 x, W x * frozen P j (t x)
      rw [parts t W G, parts t W (fun f _ => frozen P j f)]
      refine sum_le_sum fun f _ => ?_
      let V := cell t W f
      have use (k g) (go : Next j f k g) (lk : k ≤ 26) :
          (𝔼 x, V x * bill step n k g x) ≤ (𝔼 x, V x) * (P.Uq k : ℝ) :=
        ih k g lk V (a.descend step safe lt ok go)
      cases f with
      | skip g =>
        have z := use j g (.skip g) hj
        rw [expect_mul] at z
        exact z
      | fresh w b =>
        rcases b with ⟨c, _ | g⟩
        · exact le_rfl
        · exact cont g (bill step n (j+1)) _ c (use _ g (.fresh w c g) lt)
      | old b =>
        rcases b with ⟨c, _ | g⟩
        · exact le_rfl
        · exact cont g (bill step n (j+1)) _ c (use _ g (.old c g) lt)
    · simpa only [bill, if_neg lt] using base j hj W ok.1

theorem upper [Nonempty X] (hP : P.Valid) (safe : a.Moves step) (pay : Paid P a step)
    (n : ℕ) (h : H) (ready : ∀ x, a.ready n 0 h x) :
    (𝔼 x, bill step n 0 h x) ≤ (P.Uq 0 : ℝ) := by
  have ok : a.Prefix n 0 h (fun _ => 1) :=
    ⟨fun _ => zero_le_one, fun x _ => ⟨ready x, fun _ _ => rfl⟩⟩
  simpa only [one_mul, Fintype.expect_const] using estimate a step hP safe pay n 0 h (by decide) _ ok

omit [Fintype X] in
/-- The top level: `T ≤ Uq 0` leaves `R·T ≤ R^(BUDGET_SIGN − a₀)`. -/
theorem top (hP : P.Valid) {T : ℝ} (hT : T ≤ (P.Uq 0 : ℝ)) :
    R * T ≤ R ^ (BUDGET_SIGN - (P.S.ws.getD 0 (0,0,0,1,0)).1) := by
  set a₀ := (P.S.ws.getD 0 (0,0,0,1,0)).1 with ha₀
  have p := zero_lt_one.trans_le rate_one
  have hr := p.le
  have hU : 0 ≤ (P.Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (hP.Uone 0 (by decide))
  have hR : R ≤ (P.S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hP.2.2.2.1)
  have hz := Uniform2752.PhysSheet.row_bound hP.2.2.2.2.1 hP.2.2.2.2.2.1 0 (by decide)
  have bound : R ^ a₀ * R * T < (2 : ℝ)^16 := by
    by_cases hT0 : T ≤ 0
    · have : R ^ a₀ * R * T ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hr _) hr) hT0
      exact this.trans_lt (by positivity)
    refine (mul_le_mul_of_nonneg_left hT (mul_nonneg (pow_nonneg hr _) hr)).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul hz hR hr ((pow_nonneg hr _).trans hz)) hU).trans_lt ?_
    exact_mod_cast hP.2.2.1
  apply le_of_mul_le_mul_left _ (pow_pos p a₀)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hP.2.2.2.2.2.2.1]
  refine bound.le.trans_eq ?_
  rw [R, Alias29.Signing.rate_pow, ← Real.rpow_natCast (2:ℝ) 16]
  norm_num [BUDGET_SIGN]

/-- **The actual-tape budget** for a physical sheet. -/
theorem remaining [Nonempty X] (hP : P.Valid) (safe : a.Moves step) (pay : Paid P a step)
    (n : ℕ) (h : H) (ready : ∀ x, a.ready n 0 h x) :
    R * (𝔼 x, bill step n 0 h x) ≤ R ^ (BUDGET_SIGN - (P.S.ws.getD 0 (0,0,0,1,0)).1) :=
  top hP (upper a step hP safe pay n h ready)

#print axioms resample
#print axioms estimate
#print axioms remaining

end
end Uniform2752.PhysTape
