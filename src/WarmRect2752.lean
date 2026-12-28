import WarmClip2752

namespace WarmRect2752
open WarmRaw2752 WarmSheet2752 WarmAxis2752 WarmClip2752
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

def line (g : Layout) := g.bits*g.cols
def rect (g : Layout) (u : Row) :=
  encode (line g) (fun s => encode g.bits (u s) g.cols) g.rows

theorem splitAt (b : Nat) (a : Nat → Nat) (j k : Nat) :
    encode b a (j+k) = encode b a j + encode b (fun i => a (j+i)) k * 2^(b*j) := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    rw [Nat.add_succ, encode, ih, encode, Nat.add_mul, Nat.mul_add b j k, Nat.pow_add]
    ac_rfl

theorem rect_eq (g : Layout) (u : Row) :
    rect g u = encode g.bits (flat g u) (size g) := by
  unfold rect size
  generalize g.rows = m
  induction m with
  | zero => simp [encode]
  | succ m ih =>
    have h : encode g.bits (fun i => flat g u (m*g.cols+i)) g.cols =
        encode g.bits (u m) g.cols := by
      suffices a : ∀ j ≤ g.cols, encode g.bits (fun i => flat g u (m*g.cols+i)) j =
          encode g.bits (u m) j from a _ (Nat.le_refl _)
      intro j
      induction j with
      | zero => intro; rfl
      | succ j hj =>
        intro h
        have lt : j < g.cols := h
        have hc : 0 < g.cols := by omega
        rw [encode, hj (by omega), encode, flat, Nat.add_comm (m*g.cols), Nat.mul_comm m,
          Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt lt, Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    rw [Nat.succ_mul, splitAt g.bits (flat g u) (m*g.cols) g.cols, encode, ih, h]
    rw [show line g*m = g.bits*(m*g.cols) by unfold line; ac_rfl]

theorem rect_sheet {g : Layout} (hg : Positive g) (n : Nat) (u : Row) :
    rect g (localRow g n u) = sheet g n u := by
  rw [rect_eq, sheet, sample_eq hg]

theorem encode_add (b : Nat) (u v : Nat → Nat) (k : Nat) :
    encode b (fun i => u i + v i) k = encode b u k + encode b v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [encode, ih, Nat.add_mul]; ac_rfl

theorem encode_scale (b a : Nat) (u : Nat → Nat) (k : Nat) :
    encode b (fun i => a*u i) k = a*encode b u k := by
  induction k with
  | zero => simp [encode]
  | succ k ih => simp only [encode, ih, Nat.mul_add, Nat.mul_assoc]

theorem rect_add (g : Layout) (u v : Row) :
    rect g (add u v) = rect g u + rect g v := by
  unfold rect add
  simp only [encode_add]

theorem rect_scale (g : Layout) (k : Nat) (u : Row) :
    rect g (scale k u) = k*rect g u := by
  unfold rect scale
  simp only [encode_scale]

theorem shift (b : Nat) (f : Nat → Nat) (k : Nat) :
    encode b (move true f) (k+1) = encode b f k * 2^b := by
  induction k with
  | zero => simp [encode,move]
  | succ k ih =>
    rw [encode, ih, encode, Nat.add_mul, Nat.mul_succ b k, Nat.pow_add]
    simp [move,Nat.mul_assoc]

def factor (a : Bool) (b : Nat) := if a then 2^b else 1

theorem moved (a : Bool) (b : Nat) (f : Nat → Nat) (k : Nat)
    (h : a = true → f (k-1) = 0) :
    encode b (move a f) k = encode b f k * factor a b := by
  cases a with
  | false => unfold move; simp [factor]
  | true =>
    cases k with
    | zero => simp [encode]
    | succ k =>
      have z : f k = 0 := h rfl
      rw [shift, encode, z]
      simp [factor]

theorem rect_tap (g : Layout) (a b : Bool) (u : Row)
    (hs : a = true → ∀ i, u (g.rows-1) i = 0)
    (hi : b = true → ∀ s, u s (g.cols-1) = 0) :
    rect g (tap a b u) = rect g u * factor a (line g) * factor b g.bits := by
  let v := fun s => encode g.bits (u s) g.cols
  have e : (fun s => encode g.bits (tap a b u s) g.cols) =
      fun s => factor b g.bits * move a v s := by
    funext s
    rw [Nat.mul_comm]
    cases a with
    | false => exact moved b g.bits (u s) g.cols (fun hb => hi hb _)
    | true =>
      by_cases h : s = 0
      · have z : tap true b u s = fun _ => 0 := by funext i; simp [tap, move, h]
        rw [z, blank]
        simp [move,h]
      · have q : tap true b u s = move b (u (s-1)) := by funext i; simp [tap, move, h]
        rw [q, moved _ _ _ _ (fun hb => hi hb _)]
        simp [move, h, v]
  have z : a = true → v (g.rows-1) = 0 := by
    intro ha
    have eq : u (g.rows-1) = fun _ => 0 := funext (hs ha)
    unfold v
    rw [eq, blank]
  rw [rect, e, encode_scale, moved _ _ _ _ z, Nat.mul_comm]
  rfl

end WarmRect2752
