import WarmRect2752

namespace WarmPush2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmAxis2752 WarmClip2752 WarmRect2752
open WarmTotal2752 (padding)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

def cell (g : Layout) (a b : Bool) (k : Nat) :=
  k * factor a (line g) * factor b g.bits

def mix (g : Layout) (f : Level) (p : Nat) :=
  cell g g.flipS g.flipH (max f.a (p*f.b)) +
  cell g g.flipS (!g.flipH) f.b +
  cell g (!g.flipS) g.flipH (max f.c (p*f.e)) +
  cell g (!g.flipS) (!g.flipH) f.e

def Safe (g : Layout) (f : Level) (n : Nat) :=
  (g.keepH < g.cols ∨ n+1 < g.cols) ∧
  (g.keepS < g.rows ∨ (g.flipS = false ∧ f.c = 0 ∧ f.e = 0))

theorem single_cell (g : Layout) (u : Row) (a b : Bool) (k : Nat)
    (hs : a = true → k ≠ 0 → ∀ i, u (g.rows-1) i = 0)
    (hi : ∀ s, u s (g.cols-1) = 0) :
    rect g (scale k (tap a b u)) = cell g a b k * rect g u := by
  rw [rect_scale, cell]
  by_cases h : k = 0
  · simp [h]
  rw [rect_tap _ _ _ _ (fun ha => hs ha h) (fun _ => hi)]
  ac_rfl

theorem mix_eq (g : Layout) (x : Mode) (f : Level) (n : Nat) (u : Row)
    (safe : Safe g f n) (hg : Positive g) :
    rect g (stencil g x f n (localRow g n u)) = mix g f (padding x n) * sheet g n u := by
    obtain ⟨h,s⟩ := safe
    have hi : ∀ s, localRow g n u s (g.cols-1) = 0 := by
      intro t
      rcases h with h|h
      · have e : ¬g.cols-1 < g.keepH := by omega
        simp [localRow,clip,e]
      · have e : ¬g.cols-1 ≤ n := by omega
        simp [localRow,clip,turn,orient,e]
    have edge : g.keepS < g.rows → ∀ i, localRow g n u (g.rows-1) i = 0 := by
      intro lt i
      have e : ¬g.rows-1 < g.keepS := by omega
      simp [localRow,clip,e]
    have lo : g.flipS = true → ∀ i, localRow g n u (g.rows-1) i = 0 := by
      intro a
      exact edge (s.resolve_right (fun b => by simp [a] at b))
    have up : max f.c (padding x n*f.e) ≠ 0 → ∀ i, localRow g n u (g.rows-1) i = 0 := by
      intro a
      exact edge (s.resolve_right (fun b => a (by simp [b.2.1,b.2.2])))
    have high : f.e ≠ 0 → ∀ i, localRow g n u (g.rows-1) i = 0 := by
      intro a
      exact edge (s.resolve_right (fun b => a b.2.2))
    simp only [stencil, rect_add, mix, Nat.add_mul, ← rect_sheet hg]
    rw [single_cell _ _ _ _ _ (fun a _ => lo a) hi,
        single_cell _ _ _ _ _ (fun a _ => lo a) hi,
        single_cell _ _ _ _ _ (fun _ => up) hi,
        single_cell _ _ _ _ _ (fun _ => high) hi]


theorem cell_mono (g : Layout) (a b : Bool) {k l : Nat} (h : k ≤ l) :
    cell g a b k ≤ cell g a b l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

theorem mix_mono (g : Layout) (f : Level) {p q : Nat} (hp : p ≤ q) :
    mix g f p ≤ mix g f q := by
  have a := Nat.mul_le_mul_right f.b hp
  have b := Nat.mul_le_mul_right f.e hp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cell_mono _ _ _ (by omega))
    (Nat.le_refl _)) (cell_mono _ _ _ (by omega))) (Nat.le_refl _)

end WarmPush2752
