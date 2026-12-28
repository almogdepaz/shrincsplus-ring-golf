import WarmSheet2752

namespace WarmQuadrant2752
open WarmDemand2752 WarmPlanes2752 WarmRaw2752 WarmSheet2752
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

def read (w b i : Nat) := (w >>> (b*i)) % 2^b

theorem extract (b : Nat) (a : Nat → Nat) (k i : Nat)
    (ha : ∀ t, a t < 2^b) (hi : i < k) (z : Nat) :
    read (encode b a k + 2^(b*k)*z) b i = a i := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    have eq : encode b a (k+1) + 2^(b*(k+1))*z =
        encode b a k + 2^(b*k)*(a k + 2^b*z) := by
      rw [encode, Nat.mul_succ, Nat.pow_add, Nat.mul_add (2^(b*k))]
      ac_rfl
    rw [eq]
    by_cases h : i = k
    · subst i
      rw [read, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (fits b a k ha), Nat.zero_add, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha k)]
    exact ih (by omega) _

theorem pack_ext (p : Nat) (a : Nat → Nat) (n : Nat) :
    ∃ z, pack p a n = a n + 2^p*z := by
  cases n with
  | zero => exact ⟨0, by simp [pack]⟩
  | succ n => exact ⟨pack p a n, rfl⟩

theorem sample_lt (g : Layout) (n : Nat) (u : Row)
    (hu : ∀ s i, u s i < 2^g.bits) (i : Nat) : sample g n u i < 2^g.bits := by
  have z : 0 < (2:Nat)^g.bits := Nat.pow_pos (by decide)
  unfold sample
  split
  · split
    · exact hu _ _
    · exact z
  · dsimp only
    split
    · exact hu _ _
    · exact z

def word (g : Layout) (x : Mode) (fs : List Level) (r d : Nat) :=
  pack (plane g) (fun n => sheet g n (raw x fs n r)) d

variable {g : Layout} {x : Mode} {fs : List Level} {r D d n : Nat}

theorem position (bound : Bounded g x fs D) (hr : r ≤ 512) (hd : d ≤ D) (hn : n ≤ d)
    (i : Nat) (hi : i < size g) :
    read (word g x fs r d) g.bits ((d-n)*size g+i) = sample g n (raw x fs n r) i := by
  let a := fun t => sheet g t (raw x fs t r)
  have ha : ∀ t ≤ d, a t < 2^(plane g) :=
    fun t ht => sheet_fits _ _ _ (bound r t hr (Nat.le_trans ht hd))
  have e : g.bits*((d-n)*size g+i) = plane g*(d-n)+g.bits*i := by
    rw [Nat.mul_add, plane]
    ac_rfl
  obtain ⟨z,hz⟩ := pack_ext (plane g) a n
  change read (pack (plane g) a d) _ _ = _
  rw [read, e, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, drop _ _ _ _ hn ha, hz]
  exact extract g.bits _ _ _ (sample_lt g n _ (bound r n hr (Nat.le_trans hn hd))) hi z

def axis (flip : Bool) (n t : Nat) := if flip then n-t else t

theorem axis_le (flip : Bool) (n t : Nat) (ht : t ≤ n) : axis flip n t ≤ n := by
  unfold axis
  split <;> omega

theorem undo (flip : Bool) (n t : Nat) (ht : t ≤ n) :
    axis flip n (axis flip n t) = t := by
  cases flip <;> simp [axis] <;> omega

theorem coordinate (g : Layout) (n : Nat) (u : Row) (s h : Nat) (hs : s ≤ n) (hh : h ≤ n)
    (a : axis g.flipS n s < g.keepS) (b : axis g.flipH n h < g.keepH)
    (c : g.keepH ≤ g.cols) :
    sample g n u (axis g.flipS n s*g.cols + axis g.flipH n h) = u s h := by
  by_cases hn : n = 0
  · subst n
    simp [show s = 0 by omega, show h = 0 by omega, axis, sample]
  have hc : 0 < g.cols := by omega
  have lt := Nat.lt_of_lt_of_le b c
  unfold sample
  rw [if_neg hn, Nat.add_comm, Nat.mul_comm (axis g.flipS n s),
    Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt lt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have p := axis_le g.flipS n s hs
  have q := axis_le g.flipH n h hh
  simp only [a,b,p,q,and_self,if_true]
  change u (axis g.flipS n (axis g.flipS n s)) (axis g.flipH n (axis g.flipH n h)) = _
  rw [undo _ _ _ hs, undo _ _ _ hh]

theorem quadrant (bound : Bounded g x fs D) (hr : r ≤ 512) (hd : d ≤ D) (hn : n ≤ d)
    (s h : Nat) (hs : s ≤ n) (hh : h ≤ n) (a : axis g.flipS n s < g.keepS)
    (b : axis g.flipH n h < g.keepH) (c : g.keepH ≤ g.cols) (e : g.keepS ≤ g.rows) :
    read (word g x fs r d) g.bits
      ((d-n)*size g + (axis g.flipS n s*g.cols + axis g.flipH n h)) = raw x fs n r s h := by
  have i : axis g.flipS n s*g.cols + axis g.flipH n h < size g := by
    have m := Nat.mul_le_mul_right g.cols (Nat.lt_of_lt_of_le a e)
    rw [Nat.succ_mul] at m
    unfold size
    omega
  rw [position bound hr hd hn _ i, coordinate g n _ s h hs hh a b c]

end WarmQuadrant2752
