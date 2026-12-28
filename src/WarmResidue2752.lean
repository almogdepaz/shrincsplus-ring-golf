import Init

namespace WarmResidue2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

def Same (p a b : Nat) := ∃ i j, a+p*i = b+p*j

variable {p a b c d : Nat}

theorem refl (p a : Nat) : Same p a a := ⟨0,0,rfl⟩

theorem congruent (h : Same p a b) : a%p = b%p := by
  obtain ⟨i,j,e⟩ := h
  simpa only [Nat.add_mul_mod_self_left] using congrArg (· % p) e

theorem add (h : Same p a b) (k : Same p c d) : Same p (a+c) (b+d) := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨m,n,t⟩ := k
  refine ⟨i+m,j+n,?_⟩
  rw [Nat.mul_add,Nat.mul_add p j]
  omega

theorem mul (t : Nat) (h : Same p a b) : Same p (t*a) (t*b) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨t*i,t*j,?_⟩
  rw [Nat.mul_left_comm p t, Nat.mul_left_comm p t, ← Nat.mul_add, ← Nat.mul_add, e]

theorem shift (t : Nat) (h : Same p a b) : Same (p*t) (t*a) (t*b) := by
  obtain ⟨i,j,e⟩ := h
  refine ⟨i,j,?_⟩
  rw [Nat.mul_comm p t, Nat.mul_assoc t p, Nat.mul_assoc t p, ← Nat.mul_add, ← Nat.mul_add, e]

theorem cancel (t : Nat) (h : Same p (a+t) (b+t)) : Same p a b := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by omega⟩

theorem weaken {q : Nat} (h : Same (p*q) a b) : Same p a b := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨q*i,q*j,by simpa only [Nat.mul_assoc] using e⟩

theorem trans (h : Same p a b) (k : Same p b c) : Same p a c := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨m,n,t⟩ := k
  refine ⟨i+m,j+n,?_⟩
  rw [Nat.mul_add,Nat.mul_add p j]
  omega

theorem pushed {B k l z t X Y Z U V : Nat}
    (base : a = z*b) (old : Same p X (z*Y+t*Z))
    (left : U + B*k*a = B*l*a + B*k*X)
    (right : V + B*k*b = B*l*b + B*k*Y) :
    Same (p*B) U (z*V+t*(B*k*Z)) := by
  apply cancel (B*k*a)
  rw [left]
  have rhs : z*V+t*(B*k*Z)+B*k*a = B*l*a+B*(k*(z*Y+t*Z)) := by
    calc
      z*V+t*(B*k*Z)+B*k*a = z*(V+B*k*b)+t*(B*k*Z) := by
        rw [base,Nat.mul_add]
        ac_rfl
      _ = B*l*a+B*(k*(z*Y+t*Z)) := by
        rw [right,base,Nat.mul_add,Nat.mul_add k,Nat.mul_add B (k*(z*Y))]
        ac_rfl
  rw [rhs,Nat.mul_assoc B k X]
  exact add (refl _ _) (shift B (mul k old))

end WarmResidue2752
