import WarmRep2752

namespace WarmMask2752
open WarmRaw2752 WarmSheet2752 WarmClip2752 WarmRect2752 WarmPlanes2752
open WarmPacked2752 WarmRep2752
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

theorem high (a b p : Nat) : (a &&& b)/2^p = (a/2^p &&& b/2^p) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_and]

theorem split_and {a b p : Nat} (ha : a < 2^p) (hb : b < 2^p) (x y : Nat) :
    (a+2^p*x) &&& (b+2^p*y) = (a &&& b)+2^p*(x &&& y) := by
  have pos : 0 < (2:Nat)^p := Nat.pow_pos (by decide)
  have eq := Nat.mod_add_div ((a+2^p*x) &&& (b+2^p*y)) (2^p)
  rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, high,
    Nat.add_mul_div_left _ _ pos, Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at eq
  exact eq.symm

theorem encode_and (p k : Nat) (a b : Nat → Nat) (ha : ∀ i, a i < 2^p)
    (hb : ∀ i, b i < 2^p) :
    encode p a k &&& encode p b k = encode p (fun i => a i &&& b i) k := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode]
    rw [Nat.mul_comm (a k), Nat.mul_comm (b k), split_and (fits p a k ha) (fits p b k hb), ih,
      Nat.mul_comm (2^(p*k))]

def maskRow (g : Layout) := clip g (fun _ _ => 2^g.bits-1)

theorem mask_fit (g : Layout) (s i : Nat) : maskRow g s i < 2^g.bits := by
  have pos : 0 < (2:Nat)^g.bits := Nat.pow_pos (by decide)
  simp only [maskRow,clip]
  split <;> omega

theorem rect_fit (g : Layout) (u : Row) (hu : ∀ s i, u s i < 2^g.bits) :
    rect g u < 2^plane g := by
  rw [rect_eq]
  exact fits g.bits _ _ (fun _ => hu _ _)

theorem masked (g : Layout) (u : Row) (hu : ∀ s i, u s i < 2^g.bits) :
    rect g u &&& rect g (maskRow g) = rect g (clip g u) := by
  rw [rect_eq,rect_eq,rect_eq,encode_and g.bits (size g) (flat g u) (flat g (maskRow g)) (fun _ => hu _ _) (fun _ => mask_fit g _ _)]
  apply congrArg (fun a => encode g.bits a (size g))
  funext t
  simp only [flat,maskRow,clip]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hu _ _)]
  · exact Nat.and_zero _

def pattern (g : Layout) (d : Nat) :=
  let m := rect g (maskRow g)
  pack (plane g) (fun _ => m) d

def trim (g : Layout) (d w : Nat) := w &&& pattern g d

theorem law (g : Layout) : MaskLaw g (trim g) := by
  intro d v fit
  unfold trim pattern render
  dsimp only
  induction d with
  | zero => exact masked g (v 0) (fit 0 (Nat.le_refl _))
  | succ d ih =>
    have ht := ih (fun n hn => fit n (by omega))
    simp only [pack]
    rw [split_and (rect_fit g _ (fit (d+1) (Nat.le_refl _))) (rect_fit g _ (mask_fit g)),
      masked g _ (fit _ (Nat.le_refl _)), ht]

end WarmMask2752
