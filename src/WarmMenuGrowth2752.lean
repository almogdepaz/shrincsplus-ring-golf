import Init

namespace WarmMenuGrowth2752
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option Elab.async false

def Good (P B k n j x : Nat) : Prop :=
  1024*x ≤ k*(P*B)^n*P^j

theorem shrink {P B k n j x y : Nat} (h : Good P B k n j x) (hy : y ≤ x) :
    Good P B k n j y :=
  Nat.le_trans (Nat.mul_le_mul_left 1024 hy) h

theorem base {P B l k j w x : Nat} (hl : l ≤ k) (hw : w ≤ P^j)
    (hx : Good P B l 0 0 x) : Good P B k 0 j (w*x) := by
  unfold Good at *
  simp only [Nat.pow_zero, Nat.mul_one] at hx ⊢
  calc
    1024*(w*x) = (1024*x)*w := by ac_rfl
    _ ≤ k*P^j := Nat.mul_le_mul (Nat.le_trans hx hl) hw

theorem merge {P B l k u m n j w x y : Nat}
    (gap : l*B+k*m ≤ u*B) (hw : w ≤ P^j)
    (hx : Good P B l (n+1) 0 x) (hy : Good P B k n (j+1) y) :
    Good P B u (n+1) j (w*x + m*y) := by
  unfold Good at *
  rw [Nat.pow_zero, Nat.mul_one] at hx
  calc
    1024*(w*x+m*y) = (1024*x)*w + (1024*y)*m := by
      rw [Nat.mul_add]
      ac_rfl
    _ ≤ (l*(P*B)^(n+1))*P^j + (k*(P*B)^n*P^(j+1))*m :=
      Nat.add_le_add (Nat.mul_le_mul hx hw) (Nat.mul_le_mul_right m hy)
    _ = (l*B+k*m)*((P*B)^n*P^(j+1)) := by
      rw [Nat.pow_succ (P*B), Nat.pow_succ P, Nat.add_mul]
      ac_rfl
    _ ≤ u*B*((P*B)^n*P^(j+1)) := Nat.mul_le_mul_right _ gap
    _ = u*(P*B)^(n+1)*P^j := by
      rw [Nat.pow_succ (P*B), Nat.pow_succ P]
      ac_rfl

theorem anchor {P B l k u m n x y : Nat}
    (gap : l*B+k*m ≤ u*B)
    (hx : Good P B l (n+1) 0 x) (hy : Good P B k n 0 y) :
    Good P B u (n+1) 0 (x + m*(P*y)) := by
  have hp : Good P B k n (0+1) (P*y) := by
    unfold Good at *
    rw [Nat.pow_zero, Nat.mul_one] at hy
    rw [Nat.pow_one, show 1024*(P*y) = 1024*y*P by ac_rfl]
    exact Nat.mul_le_mul_right P hy
  have hw : 1 ≤ P^0 := by rw [Nat.pow_zero]; exact Nat.le_refl _
  simpa only [Nat.one_mul] using merge gap hw hx hp

def mass (xs : List (Nat × Nat)) := (xs.map Prod.fst).sum
def paid (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

theorem collect (xs : List (Nat × Nat)) (scale : Nat)
    (h : ∀ z ∈ xs, 1024*z.2 ≤ scale*z.1) :
    1024*paid xs ≤ scale*mass xs := by
  induction xs with
  | nil => simp [paid, mass]
  | cons z zs ih =>
    have a := h z (by simp)
    have b := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [paid, mass, List.map_cons, List.sum_cons, Nat.mul_add] at b ⊢
    exact Nat.add_le_add a b

theorem single {P B k n : Nat} (xs : List (Nat × Nat)) (hm : mass xs ≤ B)
    (h : ∀ z ∈ xs, ∃ x w : Nat, Good P B k n 0 x ∧ w ≤ P ∧ z.2 ≤ x*w*z.1) :
    Good P B k (n+1) 0 (paid xs) := by
  have step : ∀ z ∈ xs, 1024*z.2 ≤ (k*(P*B)^n*P)*z.1 := by
    intro z hz
    obtain ⟨x,w,hx,hw,ht⟩ := h z hz
    unfold Good at hx
    rw [Nat.pow_zero, Nat.mul_one] at hx
    calc
      1024*z.2 ≤ 1024*(x*w*z.1) := Nat.mul_le_mul_left _ ht
      _ = 1024*x*w*z.1 := by ac_rfl
      _ ≤ k*(P*B)^n*P*z.1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hw)
  unfold Good
  rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ]
  exact Nat.le_trans (collect xs _ step)
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (k*(P*B)^n*P) hm)

theorem fits {b k n j x D : Nat} (hk : k < 16384) (hd : n+j ≤ D)
    (h : Good (2^32) (2^b) k n j x) : x < 2^((32+b)*D+4) := by
  have e : (32+b)*n + 32*j ≤ (32+b)*D := by
    have a := Nat.mul_le_mul_left (32+b) hd
    rw [Nat.mul_add (32+b), Nat.add_mul 32 b j] at a
    omega
  unfold Good at h
  rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add] at h
  have t := Nat.le_trans h (Nat.mul_le_mul_left k (Nat.pow_le_pow_right
    (by decide : 0 < (2:Nat)) e))
  have pos : 0 < (2:Nat)^((32+b)*D) := Nat.pow_pos (by decide)
  have u := Nat.lt_of_le_of_lt t (Nat.mul_lt_mul_of_pos_right hk pos)
  rw [Nat.pow_add, show (2:Nat)^4 = 16 by decide]
  omega

end WarmMenuGrowth2752
