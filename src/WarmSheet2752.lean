import WarmRaw2752
import WarmPlanes2752

namespace WarmSheet2752
open WarmDemand2752 WarmSweep2752 WarmRaw2752 WarmPlanes2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

structure Layout where
  bits : Nat
  rows : Nat
  cols : Nat
  keepS : Nat
  keepH : Nat
  flipS : Bool
  flipH : Bool

def size (g : Layout) := g.rows*g.cols
def plane (g : Layout) := g.bits*size g

def encode (b : Nat) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => encode b a k + a k * 2^(b*k)

theorem fits (b : Nat) (a : Nat → Nat) (k : Nat) (ha : ∀ i, a i < 2^b) :
    encode b a k < 2^(b*k) := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    rw [encode, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(b*k))]
    calc
      encode b a k + a k * 2^(b*k) < 2^(b*k) + a k * 2^(b*k) :=
        Nat.add_lt_add_right ih _
      _ = (a k + 1)*2^(b*k) := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ 2^b * 2^(b*k) := Nat.mul_le_mul_right _ (ha k)

theorem blank (b k : Nat) : encode b (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [encode, ih]

theorem first (b k : Nat) (hk : 0 < k) :
    encode b (fun i => if i = 0 then 1 else 0) k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [encode]
    | succ k => rw [encode]; simp [ih (by omega)]

def sample (g : Layout) (n : Nat) (u : Row) (i : Nat) :=
  if n = 0 then if i = 0 then u 0 0 else 0 else
    let s := i/g.cols
    let h := i%g.cols
    if s < g.keepS ∧ h < g.keepH ∧ s ≤ n ∧ h ≤ n then
      u (if g.flipS then n-s else s) (if g.flipH then n-h else h)
    else 0

def sheet (g : Layout) (n : Nat) (u : Row) :=
  encode g.bits (sample g n u) (size g)

theorem sheet_fits (g : Layout) (n : Nat) (u : Row)
    (hu : ∀ s h, u s h < 2^g.bits) : sheet g n u < 2^(plane g) := by
  apply fits
  intro i
  have z : 0 < (2:Nat)^g.bits := Nat.pow_pos (by decide)
  unfold sample
  split
  · split
    · exact hu _ _
    · exact z
  · dsimp only
    split
    · exact hu _ _
    · exact z

theorem sheet_zero (g : Layout) (n : Nat) : sheet g n zero = 0 := by
  have e : sample g n zero = fun _ => 0 := by
    funext i
    simp [sample, zero]
  rw [sheet, e, blank]

theorem sheet_unit (g : Layout) (n : Nat) (hg : 0 < size g) :
    sheet g n (unit n) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    have e : sample g 0 (unit 0) = (fun i => if i = 0 then 1 else 0) := by
      funext i
      simp [sample, unit]
    rw [sheet, e, first _ _ hg, if_pos rfl]
  rw [unit_zero _ h, sheet_zero, if_neg h]

theorem stopped (x : Mode) (fs : List Level) (n r : Nat)
    (ht : terminal fs r = true) : raw x fs n r = unit n := by
  cases fs with
  | nil =>
    have e : r = 0 := by
      by_cases h : r = 0
      · exact h
      simp [terminal, h] at ht
    simp [raw, e]
  | cons h ts =>
    have pick_unit : ∀ prev, pick x h ts (raw x ts) n r prev = unit n := by
      intro prev
      by_cases hr : r = 0
      · simp [pick, hr]
      have a : ¬WarmPath2752.single h r := by
        intro a
        unfold WarmPath2752.single at a
        simp [terminal, hr, a] at ht
      have b : ¬WarmPath2752.many h r := by
        intro b
        unfold WarmPath2752.many at b
        simp [terminal, hr, b] at ht
      rw [pick, if_neg hr, if_neg a, if_neg b]
    cases n <;> rw [raw, level] <;> exact pick_unit _

def Bounded (g : Layout) (x : Mode) (fs : List Level) (D : Nat) : Prop :=
  ∀ r n, r ≤ 512 → n ≤ D → ∀ s h, raw x fs n r s h < 2^g.bits

def materialize (g : Layout) (x : Mode) (fs : List Level) (D : Nat)
    (hg : 0 < size g) (bound : Bounded g x fs D) : Planes fs D (plane g) where
  sheet r n := sheet g n (raw x fs n r)
  fit r n hr hn := sheet_fits g n _ (bound r n hr hn)
  unit r n _ _ ht := by rw [stopped x fs n r ht, sheet_unit g n hg]
  path r n _ _ h := by
    by_cases hp : WarmPath2752.Path fs r n
    · exact hp
    rw [raw_supported x fs n r hp, sheet_zero] at h
    exact False.elim (Nat.lt_irrefl _ h)

end WarmSheet2752
