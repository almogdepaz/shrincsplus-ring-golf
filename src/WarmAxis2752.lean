import WarmExtent2752
import WarmQuadrant2752
import WarmTotal2752

namespace WarmAxis2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmQuadrant2752 WarmExtent2752
open WarmTotal2752 (padding)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def move (inc : Bool) (f : Nat → Nat) (t : Nat) :=
  if inc then if t = 0 then 0 else f (t-1) else f t

def orient (flip : Bool) (n : Nat) (f : Nat → Nat) (t : Nat) :=
  if t ≤ n then f (axis flip n t) else 0

theorem reflect (flip inc : Bool) (n : Nat) (f : Nat → Nat)
    (hf : ∀ i, n < i → f i = 0) (t : Nat) :
    orient flip (n+1) (move inc f) t =
      move (flip != inc) (orient flip n f) t := by
  cases flip <;> cases inc <;> simp [orient, axis, move] <;> (repeat' split) <;> first
    | rfl
    | omega
    | apply hf; omega
    | symm; apply hf; omega
    | congr 1; omega

def tap (a b : Bool) (u : Row) : Row :=
  fun s i => move a (fun t => move b (u t) i) s

def turn (g : Layout) (n : Nat) (u : Row) : Row :=
  fun s i => orient g.flipS n (fun t => orient g.flipH n (u t) i) s

theorem turn_tap (g : Layout) (a b : Bool) {n : Nat} {u : Row} (hu : Fits false n u) :
    turn g (n+1) (tap a b u) =
      tap (g.flipS != a) (g.flipH != b) (turn g n u) := by
  funext s i
  have hh : ∀ t, orient g.flipH (n+1) (tap a b u t) i =
      move a (fun v => move (g.flipH != b) (orient g.flipH n (u v)) i) t := by
    intro t
    have p := fun v => reflect g.flipH b n (u v)
      (fun j hj => hu v j (Or.inr (Or.inl hj))) i
    cases a
    · exact p t
    · by_cases ht : t = 0
      · simp [orient, tap, move, ht]
      · simpa [tap, move, ht, orient] using p (t-1)
  unfold turn
  simp only [hh]
  rw [reflect]
  · unfold tap
    apply congrArg (fun z => move (g.flipS != a) z s)
    funext t
    by_cases ht : t ≤ n <;> simp [orient, move, ht]
  · intro t ht
    have e : u t = fun _ => 0 := funext fun j => hu t j (Or.inl ht)
    simp [e, orient, move]

theorem turn_add (g : Layout) (n : Nat) (u v : Row) :
    turn g n (add u v) = add (turn g n u) (turn g n v) := by
  funext s i
  unfold turn orient add
  by_cases hs : s ≤ n <;> by_cases hi : i ≤ n <;> simp [hs,hi]

theorem turn_scale (g : Layout) (n k : Nat) (u : Row) :
    turn g n (scale k u) = scale k (turn g n u) := by
  funext s i
  unfold turn orient scale
  by_cases hs : s ≤ n <;> by_cases hi : i ≤ n <;> simp [hs,hi]

def stencil (g : Layout) (x : Mode) (f : Level) (n : Nat) (u : Row) :=
  let a := max f.a (padding x n*f.b)
  let c := max f.c (padding x n*f.e)
  add (add (add (scale a (tap g.flipS g.flipH u))
    (scale f.b (tap g.flipS (!g.flipH) u)))
    (scale c (tap (!g.flipS) g.flipH u)))
    (scale f.e (tap (!g.flipS) (!g.flipH) u))

theorem turn_push (g : Layout) (x : Mode) (f : Level) {n : Nat} {u : Row}
    (hu : Fits false n u) :
    turn g (n+1) (push x f n u) = stencil g x f n (turn g n u) := by
  have e : push x f n u =
      add (add (add (scale (max f.a (padding x n*f.b)) (tap false false u))
        (scale f.b (tap false true u)))
        (scale (max f.c (padding x n*f.e)) (tap true false u)))
        (scale f.e (tap true true u)) := by
    funext s i
    by_cases a : s = 0 <;> by_cases b : i = 0 <;>
      simp [push, add, scale, tap, move, padding, a, b]
  rw [e]
  simp only [turn_add, turn_scale, turn_tap g _ _ hu]
  cases h : g.flipS <;> cases k : g.flipH <;> simp [stencil, h, k]

end WarmAxis2752
