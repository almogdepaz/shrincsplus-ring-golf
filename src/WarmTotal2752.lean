import WarmRaw2752

namespace WarmTotal2752
open WarmDemand2752 WarmRaw2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

def acc (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => acc f n + f (n+1)

theorem plus (f g : Nat → Nat) (N : Nat) :
    acc (fun i => f i + g i) N = acc f N + acc g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [acc, ih]; omega

theorem times (k : Nat) (f : Nat → Nat) (N : Nat) :
    acc (fun i => k*f i) N = k*acc f N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [acc, ih, Nat.mul_add]

theorem blank (N : Nat) : acc (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [acc, ih]

theorem point (f : Nat → Nat) (N i : Nat) (hi : i ≤ N) : f i ≤ acc f N := by
  induction N with
  | zero => rw [show i = 0 by omega, acc]; exact Nat.le_refl _
  | succ N ih =>
    rw [acc]
    by_cases h : i = N+1
    · rw [h]; omega
    have := ih (by omega)
    omega

theorem mono (f g : Nat → Nat) (N : Nat) (h : ∀ i, f i ≤ g i) :
    acc f N ≤ acc g N := by
  induction N with
  | zero => exact h 0
  | succ N ih => exact Nat.add_le_add ih (h _)

def lag (f : Nat → Nat) (i : Nat) := if i = 0 then 0 else f (i-1)

theorem lag_eq (f : Nat → Nat) (N : Nat) : acc (lag f) (N+1) = acc f N := by
  induction N with
  | zero => simp [acc, lag]
  | succ N ih => rw [acc, ih, acc]; simp [lag]

theorem lag_le (f : Nat → Nat) (N : Nat) : acc (lag f) N ≤ acc f N := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ N => rw [lag_eq, acc]; omega

def total (N : Nat) (u : Row) := acc (fun s => acc (u s) N) N
def down (u : Row) : Row := fun s i => if s = 0 then 0 else u (s-1) i
def right (u : Row) : Row := fun s => lag (u s)

theorem entry (N : Nat) (u : Row) (s i : Nat) (hs : s ≤ N) (hi : i ≤ N) :
    u s i ≤ total N u :=
  Nat.le_trans (point (u s) N i hi) (point (fun t => acc (u t) N) N s hs)

theorem total_add (N : Nat) (u v : Row) :
    total N (add u v) = total N u + total N v := by
  unfold total add
  simp only [plus]

theorem total_scale (N k : Nat) (u : Row) : total N (scale k u) = k*total N u := by
  unfold total scale
  simp only [times]

theorem total_zero (N : Nat) : total N zero = 0 := by unfold total zero; simp only [blank]

theorem spike (N : Nat) : acc (fun i => if i = 0 then 1 else 0) N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [acc, ih]; simp

theorem total_unit (N : Nat) : total N (unit 0) = 1 := by
  have eq : (fun s => acc (unit 0 s) N) = fun s => if s = 0 then 1 else 0 := by
    funext s
    by_cases h : s = 0
    · unfold unit; simp [h, spike]
    · unfold unit; simp [h, blank]
  rw [total, eq, spike]

theorem total_down (N : Nat) (u : Row) : total N (down u) ≤ total N u := by
  have eq : (fun s => acc (down u s) N) = lag (fun s => acc (u s) N) := by
    funext s
    unfold down; by_cases h : s = 0 <;> simp [lag, h, blank]
  rw [total, eq]
  exact lag_le _ _

theorem total_right (N : Nat) (u : Row) : total N (right u) ≤ total N u :=
  mono _ _ _ (fun s => lag_le (u s) N)

def cost (f : Level) := max f.a (194*f.b) + f.b + max f.c (194*f.e) + f.e
def padding (x : Mode) (n : Nat) := if x.fresh = true ∧ n = 0 then 12 else x.pad

theorem decompose (x : Mode) (f : Level) (n : Nat) (u : Row) :
    push x f n u =
      add (add (add (scale (max f.a (padding x n*f.b)) u) (scale f.b (right u)))
        (scale (max f.c (padding x n*f.e)) (down u))) (scale f.e (down (right u))) := by
  funext s i
  by_cases a : s = 0 <;> by_cases b : i = 0 <;>
    simp [push, add, scale, right, down, lag, padding, a, b]

theorem total_push (x : Mode) (f : Level) (n N : Nat) (u : Row) (hx : x.pad ≤ 194) :
    total N (push x f n u) ≤ cost f * total N u := by
  have p : padding x n ≤ 194 := by unfold padding; split <;> omega
  have a := Nat.mul_le_mul_right f.b p
  have b := Nat.mul_le_mul_right f.e p
  rw [decompose]
  simp only [total_add, total_scale, cost, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (total_right N u)))
    (Nat.mul_le_mul (by omega) (total_down N u)))
    (Nat.mul_le_mul_left _ (Nat.le_trans (total_down N (right u)) (total_right N u)))

end WarmTotal2752
