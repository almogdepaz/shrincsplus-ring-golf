import WarmRaw2752

namespace WarmExtent2752
open WarmDemand2752 WarmRaw2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

def Fits (front : Bool) (n : Nat) (u : Row) : Prop :=
  ∀ s i, n < s ∨ n < i ∨ (front = true ∧ 0 < s) → u s i = 0

def Allowed (front : Bool) (f : Level) : Prop := front = true → f.c = 0 ∧ f.e = 0

variable {front : Bool} {n : Nat} {u v : Row}

theorem blank : Fits front n zero := fun _ _ _ => rfl

theorem singleton : Fits front n (unit n) := by
  intro s i out
  unfold unit
  split <;> omega

theorem sum (hu : Fits front n u) (hv : Fits front n v) : Fits front n (add u v) := by
  intro s i out
  rw [add, hu s i out, hv s i out]

theorem scalar (k : Nat) (hu : Fits front n u) : Fits front n (scale k u) := by
  intro s i out
  rw [scale, hu s i out, Nat.mul_zero]

theorem step (x : Mode) {f : Level} (hf : Allowed front f) (hu : Fits front n u) :
    Fits front (n+1) (push x f n u) := by
  intro s i out
  have a := hu s i (by
    rcases out with a|b|c
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr c))
  have b := hu s (i-1) (by
    rcases out with a|b|c
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr c))
  by_cases h : front = true
  · obtain ⟨c,e⟩ := hf h
    simp [push, a, b, c, e]
  · have oo : n+1 < s ∨ n+1 < i := out.elim Or.inl (fun t => t.elim Or.inr (fun q => False.elim (h q.1)))
    have c := hu (s-1) i (by omega)
    have e := hu (s-1) (i-1) (by omega)
    simp [push, a, b, c, e]

theorem choices_fit (x : Mode) {fs : List Level} {w : Nat → Row}
    (hf : ∀ f ∈ fs, Allowed front f) (hw : ∀ r, Fits front n (w r)) (r : Nat) :
    Fits front (n+1) (choices x w n r fs) := by
  induction fs with
  | nil => exact blank
  | cons f fs ih =>
    rw [choices]
    exact sum (scalar _ (step x (hf f (by simp)) (hw _)))
      (ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)))

def Within (front : Bool) (z : Family) := ∀ n r, Fits front n (z n r)

theorem series_fit (x : Mode) {h : Level} {z : Family} (hf : Allowed front h)
    (hz : Within front z) (r n j : Nat) : Fits front n (series x h z r n j) := by
  induction n generalizing j with
  | zero =>
    rw [series]
    split
    · exact scalar _ (hz _ _)
    · exact blank
  | succ n ih =>
    rw [series]
    split
    · exact sum (scalar _ (hz _ _)) (step x hf (ih _))
    · exact blank

theorem level_fit (x : Mode) {h : Level} {ts : List Level} {z : Family}
    (hf : ∀ f ∈ h::ts, Allowed front f) (hz : Within front z) :
    Within front (level x h ts z) := by
  have hh := hf h (by simp)
  intro d
  induction d with
  | zero =>
    intro r
    rw [level, pick]
    split
    · exact singleton
    split
    · rw [choices_zero _ _ _ _ _ (fun _ _ => rfl)]
      exact blank
    split
    · exact series_fit x hh hz _ _ _
    · exact singleton
  | succ d ih =>
    intro r
    rw [level, pick]
    split
    · exact singleton
    split
    · exact choices_fit x hf ih _
    split
    · exact series_fit x hh hz _ _ _
    · exact singleton

theorem raw_fit (x : Mode) {fs : List Level} (hf : ∀ f ∈ fs, Allowed front f) :
    Within front (raw x fs) := by
  induction fs with
  | nil =>
    intro d r
    simp only [raw]
    split
    · exact singleton
    · exact blank
  | cons h ts ih =>
    exact level_fit x hf (ih (fun f hm => hf f (List.mem_cons_of_mem _ hm)))

theorem outside (x : Mode) (fs : List Level) (d r s i : Nat) (out : d < s ∨ d < i) :
    raw x fs d r s i = 0 :=
  raw_fit (front := false) x (fs := fs) (fun _ _ h => by cases h) d r s i (by omega)

end WarmExtent2752
