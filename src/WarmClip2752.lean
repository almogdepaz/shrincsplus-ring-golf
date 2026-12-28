import WarmAxis2752

namespace WarmClip2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmQuadrant2752 WarmExtent2752 WarmAxis2752
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def clip (g : Layout) (u : Row) : Row :=
  fun s i => if s < g.keepS ∧ i < g.keepH then u s i else 0

def localRow (g : Layout) (n : Nat) (u : Row) := clip g (turn g n u)

def flat (g : Layout) (u : Row) (t : Nat) := u (t/g.cols) (t%g.cols)

def Positive (g : Layout) := 0 < g.cols ∧ 0 < g.keepS ∧ 0 < g.keepH

theorem sample_eq {g : Layout} (hg : Positive g) (n : Nat) (u : Row) :
    sample g n u = flat g (localRow g n u) := by
  funext t
  unfold sample flat localRow clip turn orient
  by_cases hn : n = 0
  · subst n
    obtain ⟨a,b,c⟩ := hg
    by_cases ht : t = 0
    · simp [ht,b,c,axis]
    have no : t/g.cols ≠ 0 ∨ t%g.cols ≠ 0 := by
      by_cases h : t/g.cols = 0
      · have eq := Nat.mod_add_div t g.cols
        rw [h,Nat.mul_zero] at eq
        omega
      · exact Or.inl h
    rcases no with h|h <;> simp [ht,h]
  · by_cases a : t/g.cols < g.keepS <;> by_cases b : t%g.cols < g.keepH <;>
      by_cases c : t/g.cols ≤ n <;> by_cases d : t%g.cols ≤ n <;> simp [hn,a,b,c,d,axis]

theorem clip_add (g : Layout) (u v : Row) :
    clip g (add u v) = add (clip g u) (clip g v) := by
  funext s i
  unfold clip add
  by_cases h : s < g.keepS ∧ i < g.keepH <;> simp [h]

theorem clip_scale (g : Layout) (k : Nat) (u : Row) :
    clip g (scale k u) = scale k (clip g u) := by
  funext s i
  unfold clip scale
  by_cases h : s < g.keepS ∧ i < g.keepH <;> simp [h]

theorem interior (g : Layout) (a b : Bool) (u : Row) (s i : Nat)
    (hs : s < g.keepS) (hi : i < g.keepH) :
    tap a b (clip g u) s i = tap a b u s i := by
  have p : s-1 < g.keepS := by omega
  have q : i-1 < g.keepH := by omega
  simp [tap, move, clip, hs, hi, p, q]

theorem clip_stencil (g : Layout) (x : Mode) (f : Level) (n : Nat) (u : Row) :
    clip g (stencil g x f n (clip g u)) = clip g (stencil g x f n u) := by
  funext s i
  by_cases a : s < g.keepS ∧ i < g.keepH
  · rw [clip,if_pos a]; conv => rhs; rw [clip, if_pos a]
    simp only [stencil,add,scale,interior g _ _ u s i a.1 a.2]
  · simp [clip,a]

theorem pushed (g : Layout) (x : Mode) (f : Level) {n : Nat} {u : Row}
    (hu : Fits false n u) :
    clip g (stencil g x f n (localRow g n u)) = localRow g (n+1) (push x f n u) := by
  rw [localRow, clip_stencil, localRow, turn_push _ _ _ hu]

def Below (u v : Row) := ∀ s i, u s i ≤ v s i

theorem mono_tap (a b : Bool) {u v : Row} (h : Below u v) :
    Below (tap a b u) (tap a b v) := by
  intro s i
  unfold tap move
  (repeat' split) <;> first | exact h _ _ | exact Nat.le_refl _

theorem mono_scale (k : Nat) {u v : Row} (h : Below u v) :
    Below (scale k u) (scale k v) :=
  fun s i => Nat.mul_le_mul_left k (h s i)

theorem mono_add {u v w z : Row} (a : Below u v) (b : Below w z) :
    Below (add u w) (add v z) :=
  fun s i => Nat.add_le_add (a s i) (b s i)

theorem before_mask (g : Layout) (x : Mode) (f : Level) {n : Nat} {u : Row}
    (hu : Fits false n u) :
    Below (stencil g x f n (localRow g n u)) (turn g (n+1) (push x f n u)) := by
  have h : Below (localRow g n u) (turn g n u) := by
    intro s i
    unfold localRow clip
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  rw [turn_push g x f hu]
  exact mono_add (mono_add (mono_add (mono_scale _ (mono_tap _ _ h))
    (mono_scale _ (mono_tap _ _ h))) (mono_scale _ (mono_tap _ _ h)))
    (mono_scale _ (mono_tap _ _ h))

end WarmClip2752
