import Uniform2752StrictSheet

/-!
A frame-level charge for cached work: work paid once per signature, whichever attempt first
needs it, outside the per-attempt rows of a sheet. It is generic over what is cached.

The cache is a potential `φ : H → ℕ` on histories: an upper bound on the calls still owed to
cached builds from that history on. A frame drawn at history `h` is `Within φ (φ h)` an uncached
frame of the same kind when its attempt pays at most the uncached attempt's calls plus the drop
of the potential to its retry history (`φ h - φ h'`); a skip may not raise the potential. If the
uncached frames satisfy the sheet's `Law` at every level, then the actual run is at most
`R^(φ h)` times the sheet's bound: each cached call is paid once, by the potential.

* `Attempt.Within`, `Frame.Within`: the comparison of an actual and an uncached frame.
* `attempt_le`, `frame_le`: one frame, against the uncached payment at constant continuations.
* `run_cached`: `run draw n j h ≤ R^(φ h) * Uq j`.
* `moment_cached`: the signing moment `top * R * run < 2^16` when the cache fits in the moment of
  the uncached frames' sheet, `R^(φ h) * z 0 * zr * Uq 0 < 2^16`.
* `remaining_cached`: `R * run draw n 0 h ≤ R^(φ h) * R^(BUDGET_SIGN - a₀)`.
* `remaining_cached_strict`: at `strict2752`, `R * run ≤ R^(φ h) * R^3349798`.

So a cache of total cost `C = φ h₀` at the start of a signature fits when `C` is at most the room the
other once-per-signature charges leave (the top row `a₀` already holds the top tree).
-/
set_option autoImplicit false

namespace Uniform2752.CachedRun
open Alt131 (BUDGET_SIGN)
open Uniform2754.Calls (R rate_one Width)
open Uniform2754.Calls.Retry (Frame Attempt run)
open Uniform2752.Service.TariffRerun (Sheet)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

variable {H Ω : Type} [Fintype Ω]

/-- An actual attempt pays at most the uncached one plus the cache spent, `c - φ` of its retry. -/
def Attempt.Within (φ : H → ℕ) (c : ℕ) (a a' : Attempt H) : Prop :=
  a.retry = a'.retry ∧ match a.retry with
    | none => a.calls ≤ c + a'.calls
    | some h => a.calls + φ h ≤ c + a'.calls

/-- The same comparison for frames of the same kind and width. -/
def Frame.Within (φ : H → ℕ) (c : ℕ) : Frame H → Frame H → Prop
  | .skip h, .skip _ => φ h ≤ c
  | .fresh w a, .fresh w' a' => w = w' ∧ Attempt.Within φ c a a'
  | .old a, .old a' => Attempt.Within φ c a a'
  | _, _ => False

omit [Fintype Ω] in
theorem attempt_le {φ : H → ℕ} {c : ℕ} {a a' : Attempt H} (ha : Attempt.Within φ c a a')
    {u : H → ℝ} {b : ℝ} (hb : 0 ≤ b) (hu : ∀ h, u h ≤ R ^ φ h * b) :
    a.pay u ≤ R ^ c * a'.pay (fun _ => b) := by
  have r : 0 ≤ R := zero_le_one.trans rate_one
  obtain ⟨calls, retry⟩ := a
  obtain ⟨calls', retry'⟩ := a'
  obtain ⟨e, h⟩ := ha
  simp only at e h
  subst e
  unfold Attempt.pay
  cases retry with
  | none =>
    simp only [mul_one] at h ⊢
    rw [← pow_add]
    exact pow_le_pow_right₀ rate_one h
  | some k =>
    simp only at h ⊢
    calc R ^ calls * u k ≤ R ^ calls * (R ^ φ k * b) :=
          mul_le_mul_of_nonneg_left (hu k) (pow_nonneg r _)
      _ = R ^ (calls + φ k) * b := by rw [pow_add, mul_assoc]
      _ ≤ R ^ (c + calls') * b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one h) hb
      _ = R ^ c * (R ^ calls' * b) := by rw [pow_add, mul_assoc]

omit [Fintype Ω] in
theorem frame_le {φ : H → ℕ} {c : ℕ} {x x' : Frame H} (hx : Frame.Within φ c x x')
    {v u : H → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ h, v h ≤ R ^ φ h * a) (hu : ∀ h, u h ≤ R ^ φ h * b) :
    x.pay v u ≤ R ^ c * x'.pay (fun _ => a) (fun _ => b) := by
  cases x with
  | skip h =>
    cases x' with
    | skip _ =>
      simp only [Frame.Within] at hx
      simp only [Frame.pay]
      exact (hv h).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one hx) ha)
    | fresh _ _ => exact hx.elim
    | old _ => exact hx.elim
  | fresh w t =>
    cases x' with
    | skip _ => exact hx.elim
    | fresh _ _ => simpa only [Frame.pay] using attempt_le hx.2 hb hu
    | old _ => exact hx.elim
  | old t =>
    cases x' with
    | skip _ => exact hx.elim
    | fresh _ _ => exact hx.elim
    | old _ => simpa only [Frame.pay] using attempt_le hx hb hu

variable {S : Sheet}

/-- **The cached run**: the actual run is at most `R^(φ h)` times the sheet's level bound. -/
theorem run_cached (hS : S.Valid) (draw draw' : ℕ → ℕ → H → Ω → Frame H) (φ : H → ℕ)
    (law : ∀ n j h, j < 26 → S.Law (draw' n j h) j)
    (within : ∀ n j h x, Frame.Within φ (φ h) (draw n j h x) (draw' n j h x))
    (n j : ℕ) (hj : j ≤ 26) (h : H) : run draw n j h ≤ R ^ φ h * (S.Uq j : ℝ) := by
  have r : 0 ≤ R := zero_le_one.trans rate_one
  have one : ∀ j, j ≤ 26 → ∀ h : H, (1 : ℝ) ≤ R ^ φ h * (S.Uq j : ℝ) := fun j hj h =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ rate_one)
      (by exact_mod_cast hS.2.1 j hj)
  induction n generalizing j h with
  | zero => simpa [run] using one j hj h
  | succ n ih =>
    rw [run]
    split
    · rename_i lt
      have ha : 0 ≤ (S.Uq j : ℝ) := by exact_mod_cast zero_le_one.trans (hS.2.1 j hj)
      have hb : 0 ≤ (S.Uq (j+1) : ℝ) := by exact_mod_cast zero_le_one.trans (hS.2.1 (j+1) lt)
      have e : (𝔼 x, (draw n j h x).pay (run draw n j) (run draw n (j+1))) ≤
          R ^ φ h * 𝔼 x, (draw' n j h x).pay (fun _ => (S.Uq j : ℝ)) (fun _ => (S.Uq (j+1) : ℝ)) := by
        rw [mul_expect]
        exact Finset.expect_le_expect fun x _ =>
          frame_le (within n j h x) ha hb (ih j hj) (ih (j+1) lt)
      calc R * (𝔼 x, (draw n j h x).pay (run draw n j) (run draw n (j+1)))
          ≤ R * (R ^ φ h * 𝔼 x, (draw' n j h x).pay (fun _ => (S.Uq j : ℝ))
              (fun _ => (S.Uq (j+1) : ℝ))) := mul_le_mul_of_nonneg_left e r
        _ = R ^ φ h * (R * 𝔼 x, (draw' n j h x).pay (fun _ => (S.Uq j : ℝ))
              (fun _ => (S.Uq (j+1) : ℝ))) := by ring
        _ ≤ R ^ φ h * (S.Uq j : ℝ) :=
          mul_le_mul_of_nonneg_left ((law n j h lt).bound hS lt (fun _ => le_rfl)
            (fun _ => le_rfl)) (pow_nonneg r _)
    · exact one j hj h

/-- **The signing moment with the cache paid once**: the cache must fit in the sheet's moment,
`R^(φ h) * z 0 * zr * Uq 0 < 2^16`, for the sheet of the uncached frames. -/
theorem moment_cached (hS : S.Valid) (draw draw' : ℕ → ℕ → H → Ω → Frame H) (φ : H → ℕ)
    (law : ∀ n j h, j < 26 → S.Law (draw' n j h) j)
    (within : ∀ n j h x, Frame.Within φ (φ h) (draw n j h x) (draw' n j h x))
    (n : ℕ) (h : H) {top : ℝ} (ht : 0 ≤ top) (htop : top ≤ (S.z 0 : ℝ))
    (room : R ^ φ h * ((S.z 0 * S.zr * S.Uq 0 : ℚ) : ℝ) < (2 : ℝ) ^ 16) :
    top * R * run draw n 0 h < (2 : ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hU : 0 ≤ (S.Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (hS.2.1 0 (by decide))
  have hR : R ≤ (S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hS.2.2.2.1)
  refine (mul_le_mul_of_nonneg_left (run_cached hS draw draw' φ law within n 0 (by decide) h)
    (mul_nonneg ht hr)).trans_lt (lt_of_le_of_lt ?_ room)
  push_cast
  have e : top * R * (R ^ φ h * (S.Uq 0 : ℝ)) = R ^ φ h * (top * R * (S.Uq 0 : ℝ)) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul htop hR hr (ht.trans htop)) hU

/-- The sheet's level-zero bound leaves `R^(BUDGET_SIGN - a₀)`. -/
theorem level_zero (hS : S.Valid) :
    R * (S.Uq 0 : ℝ) ≤ R ^ (BUDGET_SIGN - (S.ws.getD 0 (0,0,0,1,0)).1) := by
  set a₀ := (S.ws.getD 0 (0,0,0,1,0)).1 with ha₀
  have p := zero_lt_one.trans_le rate_one
  have hr := p.le
  have hU : 0 ≤ (S.Uq 0 : ℝ) := by exact_mod_cast zero_le_one.trans (hS.2.1 0 (by decide))
  have hR : R ≤ (S.zr : ℝ) :=
    Alias29.Signing.rate_le.trans (by exact_mod_cast hS.2.2.2.1)
  have top := Sheet.row_bound hS 0 (by decide)
  have bound : R ^ a₀ * R * (S.Uq 0 : ℝ) < (2 : ℝ) ^ 16 := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul top hR hr ((pow_nonneg hr _).trans top)) hU).trans_lt ?_
    exact_mod_cast hS.2.2.1
  apply le_of_mul_le_mul_left _ (pow_pos p a₀)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hS.2.2.2.2.2.2]
  refine bound.le.trans_eq ?_
  rw [R, Alias29.Signing.rate_pow, ← Real.rpow_natCast (2:ℝ) 16]
  norm_num [BUDGET_SIGN]

/-- **The cached run leaves `R^(BUDGET_SIGN - a₀)` after paying the cache once.** -/
theorem remaining_cached (hS : S.Valid) (draw draw' : ℕ → ℕ → H → Ω → Frame H) (φ : H → ℕ)
    (law : ∀ n j h, j < 26 → S.Law (draw' n j h) j)
    (within : ∀ n j h x, Frame.Within φ (φ h) (draw n j h x) (draw' n j h x))
    (n : ℕ) (h : H) :
    R * run draw n 0 h ≤ R ^ φ h * R ^ (BUDGET_SIGN - (S.ws.getD 0 (0,0,0,1,0)).1) := by
  have r : 0 ≤ R := zero_le_one.trans rate_one
  calc R * run draw n 0 h ≤ R * (R ^ φ h * (S.Uq 0 : ℝ)) :=
        mul_le_mul_of_nonneg_left (run_cached hS draw draw' φ law within n 0 (by decide) h) r
    _ = R ^ φ h * (R * (S.Uq 0 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (level_zero hS) (pow_nonneg r _)

open Uniform2752.Service.TariffRerun.Strict2752 (strict2752 strict2752_check first_row) in
/-- At the strict sheet: `R * run ≤ R^(φ h) * R^3349798`. -/
theorem remaining_cached_strict (draw draw' : ℕ → ℕ → H → Ω → Frame H) (φ : H → ℕ)
    (law : ∀ n j h, j < 26 → strict2752.Law (draw' n j h) j)
    (within : ∀ n j h x, Frame.Within φ (φ h) (draw n j h x) (draw' n j h x))
    (n : ℕ) (h : H) :
    R * run draw n 0 h ≤ R ^ φ h * R ^ (3349798:ℕ) := by
  have g := remaining_cached (Sheet.check_sound strict2752 strict2752_check) draw draw' φ law within n h
  rwa [first_row] at g

#print axioms attempt_le
#print axioms frame_le
#print axioms run_cached
#print axioms moment_cached
#print axioms level_zero
#print axioms remaining_cached
#print axioms remaining_cached_strict

end
end Uniform2752.CachedRun
