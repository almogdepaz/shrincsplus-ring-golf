import WarmAction2752

namespace WarmRaw2752
open WarmDemand2752 WarmPath2752
open WarmAction2752 (weight price)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Row := Nat → Nat → Nat
abbrev Family := Nat → Nat → Row

structure Mode where
  pad : Nat
  fresh : Bool

def zero : Row := fun _ _ => 0
def unit (n : Nat) : Row := fun s i => if n = 0 ∧ s = 0 ∧ i = 0 then 1 else 0
def add (u v : Row) : Row := fun s i => u s i + v s i
def scale (k : Nat) (u : Row) : Row := fun s i => k * u s i

def push (x : Mode) (f : Level) (n : Nat) (u : Row) : Row :=
  let pad := if x.fresh = true ∧ n = 0 then 12 else x.pad
  fun s i =>
    max f.a (pad*f.b) * u s i +
    (if i = 0 then 0 else f.b * u s (i-1)) +
    (if s = 0 then 0 else max f.c (pad*f.e) * u (s-1) i) +
    (if s = 0 ∨ i = 0 then 0 else f.e * u (s-1) (i-1))

def choices (x : Mode) (u : Nat → Row) (n r : Nat) : List Level → Row
  | [] => zero
  | f::fs =>
    add (scale (price r f.v) (push x f n (u (r-f.v)))) (choices x u n r fs)

def series (x : Mode) (h : Level) (u : Family) (r : Nat) : Nat → Nat → Row
  | 0, j => if j ≤ (r+h.v-1)/h.v then scale (weight j) (u 0 (r-j*h.v)) else zero
  | n+1, j =>
    if j ≤ (r+h.v-1)/h.v then
      add (scale (weight j) (u (n+1) (r-j*h.v))) (push x h n (series x h u r n (j+1)))
    else zero

def pick (x : Mode) (h : Level) (ts : List Level) (u : Family)
    (n r : Nat) (prev : Nat → Row) : Row :=
  if r = 0 then unit n
  else if single h r then choices x prev (n-1) r (h::ts)
  else if many h r then series x h u r n 0
  else unit n

def level (x : Mode) (h : Level) (ts : List Level) (u : Family) : Family
  | 0, r => pick x h ts u 0 r (fun _ => zero)
  | n+1, r => pick x h ts u (n+1) r (level x h ts u n)

def raw (x : Mode) : List Level → Family
  | [] => fun n r => if r = 0 then unit n else zero
  | h::ts => level x h ts (raw x ts)

theorem push_zero (x : Mode) (f : Level) (n : Nat) : push x f n zero = zero := by
  funext s i
  simp [push, zero]

theorem choices_zero (x : Mode) (u : Nat → Row) (n r : Nat) (fs : List Level)
    (h : ∀ f ∈ fs, u (r-f.v) = zero) : choices x u n r fs = zero := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [choices, h f (by simp), push_zero, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    funext s i
    simp [add, scale, zero]

def Supported (fs : List Level) (u : Family) : Prop :=
  ∀ n r, ¬Path fs r n → u n r = zero

theorem series_zero (x : Mode) (h : Level) (ts : List Level) (u : Family)
    (hu : Supported ts u) (r n j : Nat) (hp : r ≠ 0) (ha : ¬single h r)
    (hb : many h r) (no : ¬Path (h::ts) r (n+j)) : series x h u r n j = zero := by
  induction n generalizing j with
  | zero =>
    have z := hu 0 (r-j*h.v) (fun p => no (.series hp ha hb j p))
    rw [series, z]
    split
    · funext s i
      simp [scale, zero]
    · rfl
  | succ n ih =>
    have z := hu (n+1) (r-j*h.v) (fun p => no (.series hp ha hb j p))
    have a : ¬Path (h::ts) r (n+(j+1)) := by
      rw [show n+(j+1) = n+1+j by omega]
      exact no
    rw [series, z, ih (j+1) a, push_zero]
    split
    · funext s i
      simp [add, scale, zero]
    · rfl

theorem unit_zero (n : Nat) (hn : n ≠ 0) : unit n = zero := by
  funext s i
  simp [unit, hn, zero]

theorem level_supported (x : Mode) (h : Level) (ts : List Level) (u : Family)
    (hu : Supported ts u) : Supported (h::ts) (level x h ts u) := by
  intro n
  induction n with
  | zero =>
    intro r no
    rw [level, pick]
    by_cases hp : r = 0
    · subst r
      exact False.elim (no (.unit _))
    rw [if_neg hp]
    by_cases ha : single h r
    · rw [if_pos ha]
      exact choices_zero _ _ _ _ _ (fun _ _ => rfl)
    rw [if_neg ha]
    by_cases hb : many h r
    · rw [if_pos hb]
      exact series_zero x h ts u hu r 0 0 hp ha hb no
    exact False.elim (no (.stop hp ha hb))
  | succ n ih =>
    intro r no
    rw [level, pick]
    by_cases hp : r = 0
    · rw [if_pos hp, unit_zero _ (by omega)]
    rw [if_neg hp]
    by_cases ha : single h r
    · rw [if_pos ha]
      exact choices_zero _ _ _ _ _ (fun f hf => ih (r-f.v) (fun p => no (.step hp ha f hf p)))
    rw [if_neg ha]
    by_cases hb : many h r
    · rw [if_pos hb]
      exact series_zero x h ts u hu r (n+1) 0 hp ha hb no
    rw [if_neg hb, unit_zero _ (by omega)]

theorem raw_supported (x : Mode) (fs : List Level) : Supported fs (raw x fs) := by
  induction fs with
  | nil =>
    intro n r no
    rw [raw]
    by_cases hp : r = 0
    · subst r
      have hn : n ≠ 0 := by
        intro e
        subst n
        exact no (.unit _)
      simp [unit_zero _ hn]
    simp [hp]
  | cons h ts ih => exact level_supported x h ts _ ih

theorem dead_row (x : Mode) (fs : List Level) (r d n : Nat) (hr : r ≤ 512)
    (hd : n ≤ d) (dead : ¬live fs d r) : raw x fs n r = zero :=
  raw_supported x fs n r (fun p => dead (of_path p hr hd))

end WarmRaw2752
