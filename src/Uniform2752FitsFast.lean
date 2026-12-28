import Uniform2752FitsOffsets

/-!
Statement and proofs; built in isolation before landing.

A fast exact form of `fitsK` (`Uniform2752FitsOffsets`) for an offset given as a list `ks`
(`k s = ks.getD s 0`). `fitsK` evaluates `exInt m n (b + k s)` at every grid point; each call
recomputes `below` and `binom` from scratch. Here the scaled tails `T_n[j] = m^n tail m n j` and
scaled excesses `E_n[j] = m^n excess m n j`, for `j < 33`, are carried along `n` as lists of
naturals:
`T_{n+1}[0] = m T_n[0]`, `T_{n+1}[j+1] = (m-1) T_n[j+1] + T_n[j]`, `E_{n+1} = m E_n + T_n`.
The weighted sum is accumulated with scale `m^n`, walking `ks` two entries per step, so a check
costs `O(C)` steps on lists of length 33.

* `fitsF S m C b ks H`: requires `1 ≤ b ≤ 16`, every entry of `ks` at most `16`, `0 < C`, and
  `S (b-1) m^C + S W ≤ H m^C`, where `W = m^C workloadK C m b k`.
* `fitsF_sound`: `fitsF = true` gives `(b - 1) + workloadK C m b k ≤ H / S`.
* `fitsK_of_fitsF`: hence `fitsK S m C b k H = true` for `0 < m`, `0 < S`.
-/
set_option autoImplicit false

namespace Uniform2752.Reuse
open Finset BigOperators

/-- One step of the scaled tail row. -/
def tstep (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | t :: ts => m * t :: List.zipWith (fun a c => (m - 1) * a + c) ts (t :: ts)

/-- One step of the scaled excess row, from the old tail row. -/
def estep (m : ℕ) (E T : List ℕ) : List ℕ := List.zipWith (fun e t => m * e + t) E T

def T0 : List ℕ := 1 :: List.replicate 32 0
def E0 : List ℕ := List.replicate 33 0

/-- State: tail row, excess row, accumulated weighted sum. -/
abbrev St := List ℕ × List ℕ × ℕ

def stepF (m b ka kb : ℕ) (st : St) : St :=
  (tstep m st.1, estep m st.2.1 st.1,
    m * st.2.2 + (estep m st.2.1 st.1).getD (b + ka) 0 + (estep m st.2.1 st.1).getD (b + kb) 0)

/-- The state after `n` steps, with the offset as a function. -/
def stS (m b : ℕ) (k : ℕ → ℕ) : ℕ → St
  | 0 => (T0, E0, 0)
  | n + 1 => stepF m b (k (2 * n + 2)) (k (2 * n + 3)) (stS m b k n)

/-- The same, walking the offset list. -/
def goF (m b : ℕ) : ℕ → List ℕ → St → St
  | 0, _, st => st
  | n + 1, ks, st => goF m b n (ks.drop 2) (stepF m b (ks.headD 0) (ks.tail.headD 0) st)

/-- The fast exact overhead check. -/
def fitsF (S m C b : ℕ) (ks : List ℕ) (H : ℕ) : Bool :=
  decide (1 ≤ b) && decide (b ≤ 16) && ks.all (fun x => decide (x ≤ 16)) && decide (0 < C) &&
    (let st := goF m b (C - 1) (ks.drop 2) (T0, E0, 0)
     Nat.ble (S * (b - 1) * m ^ C +
        S * (m * st.2.2 + (estep m st.2.1 st.1).getD (b + ks.getD (2 * C) 0) 0)) (H * m ^ C))

/-! ### list lemmas -/

theorem headD_drop (l : List ℕ) : ∀ n, (l.drop n).headD 0 = l.getD n 0 := by
  induction l with
  | nil => intro n; simp
  | cons a t ih =>
    intro n
    cases n with
    | zero => simp
    | succ n => simpa using ih n

theorem tail_drop' (l : List ℕ) : ∀ n, (l.drop n).tail = l.drop (n + 1) := by
  induction l with
  | nil => intro n; simp
  | cons a t ih =>
    intro n
    cases n with
    | zero => simp
    | succ n => simpa using ih n

theorem goF_eq (m b : ℕ) (kk : List ℕ) :
    ∀ n j, goF m b n (kk.drop (2 * j + 2)) (stS m b (fun s => kk.getD s 0) j) =
      stS m b (fun s => kk.getD s 0) (j + n) := by
  intro n
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    rw [goF, tail_drop', headD_drop, headD_drop, List.drop_drop]
    have e : stepF m b (kk.getD (2 * j + 2) 0) (kk.getD (2 * j + 2 + 1) 0)
        (stS m b (fun s => kk.getD s 0) j) = stS m b (fun s => kk.getD s 0) (j + 1) := rfl
    rw [e, show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by ring, ih (j + 1)]
    congr 1
    ring

theorem length_tstep (m : ℕ) (T : List ℕ) : (tstep m T).length = T.length := by
  cases T with
  | nil => rfl
  | cons t ts => simp [tstep]

theorem getD_tstep_zero (m t : ℕ) (ts : List ℕ) : (tstep m (t :: ts)).getD 0 0 = m * t := by
  simp [tstep]

theorem getD_tstep_succ (m : ℕ) (T : List ℕ) (j : ℕ) (hj : j + 1 < T.length) :
    (tstep m T).getD (j + 1) 0 = (m - 1) * T.getD (j + 1) 0 + T.getD j 0 := by
  cases T with
  | nil => simp at hj
  | cons t ts =>
    simp only [List.length_cons] at hj
    have h1 : j < (List.zipWith (fun a c => (m - 1) * a + c) ts (t :: ts)).length := by
      simp; omega
    rw [tstep, List.getD_cons_succ, List.getD_eq_getElem _ _ h1, List.getElem_zipWith,
      List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega : j < ts.length),
      List.getD_eq_getElem _ _ (by simp; omega : j < (t :: ts).length)]

theorem length_estep (m : ℕ) (E T : List ℕ) : (estep m E T).length = min E.length T.length := by
  simp [estep]

theorem getD_estep (m : ℕ) (E T : List ℕ) (j : ℕ) (hE : j < E.length) (hT : j < T.length) :
    (estep m E T).getD j 0 = m * E.getD j 0 + T.getD j 0 := by
  rw [estep, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hE, List.getD_eq_getElem _ _ hT]

theorem getD_rep (n : ℕ) : ∀ j, (List.replicate n 0).getD j 0 = 0 := by
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j => simpa [List.replicate_succ] using ih j

/-! ### invariants -/

theorem length_stS (m b : ℕ) (k : ℕ → ℕ) :
    ∀ n, (stS m b k n).1.length = 33 ∧ (stS m b k n).2.1.length = 33 := by
  intro n
  induction n with
  | zero => simp [stS, T0, E0]
  | succ n ih =>
    simp only [stS, stepF, length_tstep, length_estep, ih.1, ih.2]
    simp

variable {m : ℕ} (hm : 0 < m)
include hm

theorem rows_stS (b : ℕ) (k : ℕ → ℕ) :
    ∀ n j, j < 33 → ((stS m b k n).1.getD j 0 : ℝ) = (m : ℝ) ^ n * tail m n j ∧
      ((stS m b k n).2.1.getD j 0 : ℝ) = (m : ℝ) ^ n * excess m n j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    constructor
    · cases j with
      | zero => simp [stS, T0, tail]
      | succ j =>
        simp only [stS, T0, List.getD_cons_succ, pow_zero, one_mul, tail, getD_rep]
        simp
    · simp only [stS, E0, getD_rep, excess]
      simp
  | succ n ih =>
    intro j hj
    obtain ⟨lT, lE⟩ := length_stS m b k n
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have mp : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    constructor
    · show ((tstep m (stS m b k n).1).getD j 0 : ℝ) = (m : ℝ) ^ (n + 1) * tail m (n + 1) j
      cases j with
      | zero =>
        obtain ⟨t, ts, e⟩ : ∃ t ts, (stS m b k n).1 = t :: ts := by
          cases h : (stS m b k n).1 with
          | nil => rw [h] at lT; simp at lT
          | cons t ts => exact ⟨t, ts, rfl⟩
        rw [e, getD_tstep_zero]
        have h0 := (ih 0 (by norm_num)).1
        rw [e] at h0
        simp only [List.getD_cons_zero] at h0
        push_cast
        rw [h0]
        simp only [tail]
        ring
      | succ j =>
        rw [getD_tstep_succ m _ j (by omega)]
        push_cast
        rw [hm1, (ih (j + 1) hj).1, (ih j (by omega)).1, tail]
        field_simp
        ring
    · show ((estep m (stS m b k n).2.1 (stS m b k n).1).getD j 0 : ℝ) =
        (m : ℝ) ^ (n + 1) * excess m (n + 1) j
      rw [getD_estep m _ _ j (by omega) (by omega)]
      push_cast
      rw [(ih j hj).2, (ih j hj).1, excess]
      field_simp
      ring

/-- The scaled weighted sum: `acc_n = m^n Σ_{s < 2n+1} excess m ((s+1)/2) (b + k (s+1))`. -/
theorem acc_stS (b : ℕ) (k : ℕ → ℕ) (hb : b ≤ 16) (hk : ∀ s, k s ≤ 16) :
    ∀ n, ((stS m b k n).2.2 : ℝ) = (m : ℝ) ^ n *
      ∑ s ∈ range (2 * n + 1), excess m ((s + 1) / 2) (b + k (s + 1)) := by
  intro n
  induction n with
  | zero => simp [stS, excess]
  | succ n ih =>
    have e1 := (rows_stS hm b k (n + 1) (b + k (2 * n + 2)) (by have := hk (2 * n + 2); omega)).2
    have e2 := (rows_stS hm b k (n + 1) (b + k (2 * n + 3)) (by have := hk (2 * n + 3); omega)).2
    have split : ∑ s ∈ range (2 * (n + 1) + 1), excess m ((s + 1) / 2) (b + k (s + 1)) =
        ∑ s ∈ range (2 * n + 1), excess m ((s + 1) / 2) (b + k (s + 1)) +
          excess m (n + 1) (b + k (2 * n + 2)) + excess m (n + 1) (b + k (2 * n + 3)) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring,
        Finset.sum_range_succ (fun s => excess m ((s + 1) / 2) (b + k (s + 1))),
        Finset.sum_range_succ (fun s => excess m ((s + 1) / 2) (b + k (s + 1)))]
      rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega,
        show 2 * n + 1 + 1 + 1 = 2 * n + 3 by ring, show 2 * n + 1 + 1 = 2 * n + 2 by ring]
    rw [split]
    simp only [stS, stepF] at e1 e2 ⊢
    push_cast
    rw [e1, e2, ih]
    ring

omit hm in
theorem workloadK_split (C b : ℕ) (k : ℕ → ℕ) (hC : 0 < C) :
    workloadK C m b k = ∑ s ∈ range (2 * (C - 1) + 1), excess m ((s + 1) / 2) (b + k (s + 1)) +
      excess m C (b + k (2 * C)) := by
  unfold workloadK
  rw [show C + C = 2 * (C - 1) + 1 + 1 by omega, sum_range_succ,
    show (2 * (C - 1) + 1 + 1) / 2 = C by omega, show 2 * (C - 1) + 1 + 1 = 2 * C by omega]

theorem fitsF_sound {S C b H : ℕ} {ks : List ℕ} (hS : 0 < S) (ok : fitsF S m C b ks H = true) :
    ((b : ℝ) - 1) + workloadK C m b (fun s => ks.getD s 0) ≤ (H : ℝ) / S := by
  simp only [fitsF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hb1, hb⟩, hks⟩, hC⟩, hle⟩ := ok
  have hk : ∀ s, (fun s => ks.getD s 0) s ≤ 16 := by
    intro s
    rcases lt_or_ge s ks.length with h | h
    · show ks.getD s 0 ≤ 16
      rw [List.getD_eq_getElem _ _ h]; exact hks _ (List.getElem_mem h)
    · show ks.getD s 0 ≤ 16
      rw [List.getD_eq_default _ _ h]; omega
  have g := goF_eq m b ks (C - 1) 0
  simp only [Nat.mul_zero, Nat.zero_add] at g
  have st0 : stS m b (fun s => ks.getD s 0) 0 = (T0, E0, 0) := rfl
  rw [st0] at g
  rw [g] at hle
  have hle' := Nat.le_of_ble_eq_true hle
  obtain ⟨lT, lE⟩ := length_stS m b (fun s => ks.getD s 0) (C - 1)
  have j1 : b + ks.getD (2 * C) 0 < 33 := by have := hk (2 * C); simp only at this; omega
  rw [getD_estep m _ _ _ (by omega) (by omega)] at hle'
  have rr := rows_stS hm b (fun s => ks.getD s 0) (C - 1) _ j1
  have acc := acc_stS hm b (fun s => ks.getD s 0) hb hk (C - 1)
  have sp : (0 : ℝ) < S := by exact_mod_cast hS
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have r : ((S * (b - 1) * m ^ C + S * (m * (stS m b (fun s => ks.getD s 0) (C - 1)).2.2 +
      (m * (stS m b (fun s => ks.getD s 0) (C - 1)).2.1.getD (b + ks.getD (2 * C) 0) 0 +
        (stS m b (fun s => ks.getD s 0) (C - 1)).1.getD (b + ks.getD (2 * C) 0) 0)) : ℕ) : ℝ) ≤
      ((H * m ^ C : ℕ) : ℝ) := by
    exact_mod_cast hle'
  push_cast at r
  rw [Nat.cast_sub hb1, Nat.cast_one, acc, rr.1, rr.2] at r
  rw [workloadK_split C b _ hC, le_div_iff₀ sp]
  have eC : excess m C (b + ks.getD (2 * C) 0) = excess m (C - 1) (b + ks.getD (2 * C) 0) +
      tail m (C - 1) (b + ks.getD (2 * C) 0) / m := by
    have e : ∀ n j, excess m (n + 1) j = excess m n j + tail m n j / m := fun _ _ => rfl
    have := e (C - 1) (b + ks.getD (2 * C) 0)
    rwa [show C - 1 + 1 = C by omega] at this
  rw [eC]
  have mC : (m : ℝ) ^ C = (m : ℝ) * (m : ℝ) ^ (C - 1) := by
    rw [← pow_succ', show C - 1 + 1 = C by omega]
  rw [mC] at r
  have pos : (0 : ℝ) < (m : ℝ) * (m : ℝ) ^ (C - 1) := by positivity
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) r) pos
  field_simp

theorem fitsK_of_fitsF {S C b H : ℕ} {ks : List ℕ} (hS : 0 < S) (ok : fitsF S m C b ks H = true) :
    fitsK S m C b (fun s => ks.getD s 0) H = true :=
  (fitsK_iff hm hS _).mpr (fitsF_sound hm hS ok)

#print axioms goF_eq
#print axioms rows_stS
#print axioms acc_stS
#print axioms fitsF_sound
#print axioms fitsK_of_fitsF

end Uniform2752.Reuse
