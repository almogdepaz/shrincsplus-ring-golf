import WarmCompose2752
import WarmMask2752

namespace WarmRead2752
open WarmRaw2752 WarmPacked2752 WarmSheet2752 WarmQuadrant2752 WarmClip2752
open WarmAxis2752 WarmRect2752 WarmForward2752 WarmCompose2752
open WarmRep2752 (Small)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

variable {g : Layout} {D n : Nat} {u : Rows}

theorem finite (b k : Nat) (a : Nat → Nat) (fit : ∀ i < k, a i < 2^b) :
    encode b a k < 2^(b*k) ∧ ∀ i < k, read (encode b a k) b i = a i := by
  let t := fun i => if i < k then a i else 0
  have eq : encode b a k = encode b t k := by
    suffices ∀ j ≤ k, encode b a j = encode b t j from this _ (Nat.le_refl _)
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro h
      rw [encode,encode,ih (by omega), show t j = a j from if_pos h]
  have ht : ∀ i, t i < 2^b := by
    intro i
    unfold t
    split
    next h => exact fit i h
    next => exact Nat.pow_pos (by decide)
  rw [eq]
  refine ⟨fits b t k ht,?_⟩
  intro i hi
  simpa [t,hi] using extract b t k i ht hi 0

theorem turn_fit (small : Small g D u) (hn : n ≤ D) (s i : Nat) :
    turn g n (u n) s i < 2^g.bits := by
  have z : 0 < (2:Nat)^g.bits := Nat.pow_pos (by decide)
  unfold turn orient
  (repeat' split) <;> first | exact z | exact small n hn _ _

theorem eval_fit (small : Small g D u) :
    eval g u D < radix g^(D+1) ∧ ∀ n ≤ D, read (eval g u D) (plane g) n = coeff g u n := by
  have h := finite (plane g) (D+1) (coeff g u)
    (fun n hn => WarmMask2752.rect_fit g _ (turn_fit small (by omega : n ≤ D)))
  unfold radix
  rw [← Nat.pow_mul]
  exact ⟨h.1,fun n hn => h.2 n (by omega)⟩

def entry (g : Layout) (w n s i : Nat) :=
  read (read w (plane g) n) g.bits (axis g.flipS n s*g.cols + axis g.flipH n i)

theorem read_eval (small : Small g D u) (hn : n ≤ D) (s i : Nat) (hs : s ≤ n) (hi : i ≤ n)
    (a : axis g.flipS n s < g.rows) (b : axis g.flipH n i < g.cols) :
    entry g (eval g u D) n s i = u n s i := by
  have h : axis g.flipS n s*g.cols + axis g.flipH n i < size g := by
    have m := Nat.mul_le_mul_right g.cols a
    rw [Nat.succ_mul] at m
    unfold size
    omega
  have c : 0 < g.cols := by omega
  rw [entry,(eval_fit small).2 n hn,coeff,rect_eq]
  rw [(finite g.bits (size g) (flat g (turn g n (u n)))
      (fun _ _ => turn_fit small hn _ _)).2 _ h]
  rw [flat,Nat.add_comm,Nat.mul_comm (axis g.flipS n s),
    Nat.add_mul_div_left _ _ c,Nat.div_eq_of_lt b,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  simp only [turn,orient,axis_le _ _ _ hs,axis_le _ _ _ hi,if_true,undo _ _ _ hs,undo _ _ _ hi]

def product (g : Layout) (D w f a : Nat) :=
  let z := w % radix g
  (z*f + (w-z)*a) % (radix g^(D+1))

theorem product_eq (x : Mode) (r : Nat) {fs : List WarmDemand2752.Level}
    (hg : 0 < size g) (wide : ∀ f ∈ fs, Wide g D f) (hs : SupportedRows D u)
    (input : Small g D u) (output : Small g D (WarmFeed2752.out x u fs r)) :
    product g D (eval g u D) (eval g (WarmChoice2752.atR (raw x fs) r) D)
      (eval g (WarmChoice2752.atR (raw (ordinary x) fs) r) D) =
        eval g (WarmFeed2752.out x u fs r) D := by
  have z := (eval_fit input).2 0 (Nat.zero_le _)
  simp only [WarmQuadrant2752.read,Nat.mul_zero,Nat.shiftRight_zero] at z
  have h := compose x u r hg wide hs
  dsimp only at h
  rw [Nat.mod_eq_of_lt (eval_fit output).1] at h
  unfold product
  dsimp only
  rw [radix,z,← initial]
  exact h.symm

end WarmRead2752
