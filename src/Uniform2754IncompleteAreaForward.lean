import Uniform2754IncompletePrefixSideBudget
/-!
Forward sweeps for the side bills (docs/reduction/AreaBlocks2752.md, §4).

`Uniform2754.Forward` is a path sum on a finite set of states `S`: from state `s` each move
`z ∈ T s` goes to `next s z` with weight `p z`.  `back n τ` is the backward sum with terminal
reward `τ` (the shape of `sideReplay`), and `fwd n w` is the forward sum from the seed `w`.
`transpose` gives `∑ w · back n τ = ∑ fwd n w · τ` when `S` is closed under the moves.
`fwdStep` writes `fwd` as seed plus one push of itself, and `fwdLe` bounds it by any `G` with
`w + push G ≤ G` on `S`.

`replayBack` writes `sideReplay` as `back`.  `sideWiden` shows that a side with stop `y` may be
read on the wider band side `Y ≥ y`, because a path past `y` never returns.  `replayMono` raises
the prices.  `leftForward` then puts the left bill at every stop `y ≤ Y` as one forward sum from
`(0, -1)` on the band side `Y`, read at the states with position `y`.  So one forward pass serves
all the stops of a block.
-/
namespace Uniform2754.Forward
open Finset

variable {σ ι : Type} [DecidableEq σ] (S : Finset σ) (T : σ → Finset ι) (next : σ → ι → σ)
  (p : ι → ℚ)

/-- The backward path sum with terminal reward `τ`. -/
def back : ℕ → (σ → ℚ) → σ → ℚ
  | 0, τ => τ
  | n+1, τ => fun s => τ s + ∑ z ∈ T s, p z * back n τ (next s z)

/-- One forward step of the seed `w`. -/
def push (w : σ → ℚ) (s' : σ) : ℚ :=
  ∑ s ∈ S, ∑ z ∈ T s, w s * p z * (if next s z = s' then 1 else 0)

/-- The forward path sum from the seed `w`. -/
def fwd : ℕ → (σ → ℚ) → σ → ℚ
  | 0, w => w
  | n+1, w => fun s => w s + fwd n (push S T next p w) s

variable {S T next p}

theorem pushPair (closed : ∀ s ∈ S, ∀ z ∈ T s, next s z ∈ S) (w f : σ → ℚ) :
    ∑ s ∈ S, w s * ∑ z ∈ T s, p z * f (next s z) =
      ∑ s' ∈ S, push S T next p w s' * f s' := by
  unfold push
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun z hz => ?_
  simp only [mul_assoc,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [sum_ite_eq,if_pos (closed s hs z hz)]

theorem transpose (closed : ∀ s ∈ S, ∀ z ∈ T s, next s z ∈ S) (τ : σ → ℚ) (n : ℕ) :
    ∀ w : σ → ℚ, ∑ s ∈ S, w s * back T next p n τ s = ∑ s ∈ S, fwd S T next p n w s * τ s := by
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    simp only [back,fwd,mul_add,add_mul,sum_add_distrib]
    rw [pushPair closed,ih]

theorem pushAdd (f g : σ → ℚ) (s' : σ) :
    push S T next p (fun s => f s + g s) s' = push S T next p f s' + push S T next p g s' := by
  unfold push
  rw [←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  ring

theorem fwdStep (n : ℕ) : ∀ (w : σ → ℚ) (s : σ),
    fwd S T next p (n+1) w s = w s + push S T next p (fwd S T next p n w) s := by
  induction n with
  | zero => intro w s; rfl
  | succ n ih =>
    intro w s
    have e : fwd S T next p (n+1) w = fun s => w s + fwd S T next p n (push S T next p w) s := rfl
    rw [e,pushAdd]
    show w s + fwd S T next p (n+1) (push S T next p w) s = _
    rw [ih]

theorem pushMono (hp : ∀ z, 0 ≤ p z) {f g : σ → ℚ} (le : ∀ s ∈ S, f s ≤ g s) (s' : σ) :
    push S T next p f s' ≤ push S T next p g s' := by
  unfold push
  refine sum_le_sum fun s hs => sum_le_sum fun z _ => ?_
  have ind : (0:ℚ) ≤ if next s z = s' then 1 else 0 := by split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le s hs) (hp z)) ind

theorem pushNN (hp : ∀ z, 0 ≤ p z) {g : σ → ℚ} (nn : ∀ s ∈ S, 0 ≤ g s) (s' : σ) :
    0 ≤ push S T next p g s' := by
  have := pushMono (S := S) (T := T) (next := next) hp (f := fun _ => 0) (g := g) nn s'
  simpa [push] using this

/-- Any `G ≥ 0` with `w + push G ≤ G` on `S` bounds every forward sum from `w` on `S`. -/
theorem fwdLe (hp : ∀ z, 0 ≤ p z) (w G : σ → ℚ) (nn : ∀ s ∈ S, 0 ≤ G s)
    (fix : ∀ s ∈ S, w s + push S T next p G s ≤ G s) (n : ℕ) :
    ∀ s ∈ S, fwd S T next p n w s ≤ G s := by
  induction n with
  | zero => intro s hs; exact le_trans (le_add_of_nonneg_right (pushNN hp nn s)) (fix s hs)
  | succ n ih =>
    intro s hs
    rw [fwdStep]
    exact le_trans (add_le_add (le_refl _) (pushMono hp ih s)) (fix s hs)

end Uniform2754.Forward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open scoped Classical
noncomputable section
open OrbitLimits
namespace Stem.Layout
open _root_.Uniform2754.Forward

variable (D : Cover.Band Spot) (tiles : Finset Spot) (g : ℤ) (p : Spot → ℚ)

/-- The moves of a side: tiles that reach from position `s.1` and start after `s.2`. -/
def sideMoves (s : ℤ × ℤ) : Finset Spot :=
  tiles.filter fun z => D.reaches g s.1 z ∧ s.2 < D.left z

def sideNext (s : ℤ × ℤ) (z : Spot) : ℤ × ℤ := (D.right z, s.1+g)

def atStop (stop : ℤ) (s : ℤ × ℤ) : ℚ := if s.1 = stop then 1 else 0

theorem replayBack (stop : ℤ) (n : ℕ) : ∀ l r : ℤ,
    sideReplay D tiles g stop p n l r =
      back (sideMoves D tiles g) (sideNext D g) p n (atStop stop) (r,l) := by
  induction n with
  | zero => intro l r; rfl
  | succ n ih =>
    intro l r
    simp only [sideReplay,back,atStop,sideMoves,sideNext]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [ih]

theorem pastStop (y Y : ℤ) (n : ℕ) : ∀ l r : ℤ, y < r →
    sideReplay (D.side Y) tiles g y p n l r = 0 := by
  induction n with
  | zero => intro l r h; simp [sideReplay,ne_of_gt h]
  | succ n ih =>
    intro l r h
    rw [sideReplay,if_neg (ne_of_gt h),zero_add]
    refine sum_eq_zero fun z hz => ?_
    have adv : r < (D.side Y).right z := ((mem_filter.mp hz).2.1).2.2
    rw [ih _ _ (lt_trans h adv),mul_zero]

theorem sideWiden {y Y : ℤ} (hy : y ≤ Y) (n : ℕ) : ∀ l r : ℤ,
    sideReplay (D.side y) tiles g y p n l r = sideReplay (D.side Y) tiles g y p n l r := by
  induction n with
  | zero => intro l r; rfl
  | succ n ih =>
    intro l r
    rw [sideReplay,sideReplay]
    congr 1
    have sub : tiles.filter (fun z => (D.side y).reaches g r z ∧ l < (D.side y).left z) ⊆
        tiles.filter (fun z => (D.side Y).reaches g r z ∧ l < (D.side Y).left z) := by
      intro z hz
      obtain ⟨m,⟨⟨al,le⟩,a,b⟩,c⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨m,⟨⟨al,le_trans le hy⟩,a,b⟩,c⟩
    rw [←sum_subset sub]
    · refine sum_congr rfl fun z _ => ?_
      rw [ih]
      rfl
    · intro z hz nz
      obtain ⟨m,⟨⟨al,_⟩,a,b⟩,c⟩ := mem_filter.mp hz
      have past : y < D.right z := by
        by_contra h
        exact nz (mem_filter.mpr ⟨m,⟨⟨al,not_lt.mp h⟩,a,b⟩,c⟩)
      rw [pastStop D tiles g p y Y n _ _ (show y < (D.side Y).right z from past),mul_zero]

theorem replayRaise {p p' : Spot → ℚ} (nn : ∀ z, 0 ≤ p z) (le : ∀ z, p z ≤ p' z) (stop : ℤ)
    (n : ℕ) : ∀ l r : ℤ,
    sideReplay D tiles g stop p n l r ≤ sideReplay D tiles g stop p' n l r := by
  have nn' : ∀ z, 0 ≤ p' z := fun z => le_trans (nn z) (le z)
  induction n with
  | zero => intro l r; rfl
  | succ n ih =>
    intro l r
    rw [sideReplay,sideReplay]
    refine add_le_add (le_refl _) (sum_le_sum fun z _ => ?_)
    exact mul_le_mul (le z) (ih _ _) (replayNN D tiles g stop p nn _ _ _) (nn' z)

/-- The states of a side on the band side `Y`. -/
def sideStates (Y : ℤ) : Finset (ℤ × ℤ) := Icc 0 Y ×ˢ Icc (-1) (Y+g)

def origin (s : ℤ × ℤ) : ℚ := if s = (0,-1) then 1 else 0

theorem sideClosed (Y : ℤ) (hg : -1 ≤ g) :
    ∀ s ∈ sideStates g Y, ∀ z ∈ sideMoves (D.side Y) tiles g s,
      sideNext (D.side Y) g s z ∈ sideStates g Y := by
  intro s hs z hz
  obtain ⟨_,⟨⟨_,le⟩,_,adv⟩,_⟩ := mem_filter.mp hz
  obtain ⟨h1,h2⟩ := mem_product.mp hs
  rw [mem_Icc] at h1 h2
  have := hg
  change (D.right z, s.1+g) ∈ Icc 0 Y ×ˢ Icc (-1) (Y+g)
  rw [mem_product,mem_Icc,mem_Icc]
  change s.1 < D.right z at adv
  change D.right z ≤ Y at le
  omega

/-- **Left bills by one forward pass.** The side with stop `y ≤ Y` is the forward sum from
`(0, -1)` on the band side `Y`, summed over the states at position `y`. -/
theorem leftForward {y Y : ℤ} (hg : -1 ≤ g) (h0 : 0 ≤ Y) (hy : y ≤ Y) (n : ℕ) :
    sideReplay (D.side y) tiles g y p n (-1) 0 =
      ∑ s ∈ sideStates g Y, fwd (sideStates g Y) (sideMoves (D.side Y) tiles g)
        (sideNext (D.side Y) g) p n origin s * atStop y s := by
  rw [sideWiden D tiles g p hy,replayBack,←transpose (sideClosed D tiles g Y hg)]
  have mem : ((0:ℤ),(-1:ℤ)) ∈ sideStates g Y := by
    rw [sideStates,mem_product,mem_Icc,mem_Icc]
    omega
  rw [sum_eq_single_of_mem _ mem]
  · simp [origin]
  · intro s _ ne
    simp [origin,ne]

#print axioms leftForward
#print axioms fwdLe
#print axioms replayRaise
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
