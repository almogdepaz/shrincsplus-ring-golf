import Init

namespace WarmDemand2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

structure Level where
  v : Nat
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  policy : Nat

def index (r : Nat) := 2*(r-1)
def marked (w r : Nat) : Prop := r = 0 ∨ w.testBit (index r) = true
def full : Nat := 2^1024-1
def advance (w v : Nat) := 2^(2*v)*w + (2^(2*v)-1)

def alternatives (w : Nat) : List Level → Nat
  | [] => 0
  | f::fs => advance w f.v ||| alternatives w fs

def select (h : Level) (x y : Nat) :=
  let p := h.policy
  let q := p >>> 1
  ((p &&& x) ||| ((p ^^^ full) &&& ((q &&& y) ||| (q ^^^ full)))) &&& full

def phase (h : Level) (ts : List Level) (below : Nat → Nat) : Nat → Nat × Nat
  | 0 => (select h 0 (below 0), below 0)
  | d+1 =>
    let z := phase h ts below d
    let y := (below (d+1) ||| advance z.2 h.v) &&& full
    (select h (alternatives z.1 (h::ts)) y, y)

def support : List Level → Nat → Nat
  | [], _ => 0
  | h::ts, d => (phase h ts (support ts) d).1

def live (fs : List Level) (d r : Nat) := marked (support fs d) r

theorem marked_or (x y r : Nat) :
    marked (x ||| y) r ↔ marked x r ∨ marked y r := by
  by_cases h : r = 0
  · simp [marked, h]
  simp [marked, h, Nat.testBit_or]

theorem full_bit {r : Nat} (hr : r ≤ 512) : full.testBit (index r) = true := by
  have h : index r < 1024 := by unfold index; omega
  simp [full, Nat.testBit_two_pow_sub_one, h]

theorem marked_clip (w r : Nat) (hr : r ≤ 512) :
    marked (w &&& full) r ↔ marked w r := by
  simp [marked, Nat.testBit_and, full_bit hr]

theorem marked_advance (w v r : Nat) :
    marked (advance w v) r ↔ marked w (r-v) := by
  have small : 2^(2*v)-1 < (2:Nat)^(2*v) := by
    have hp : 0 < (2:Nat)^(2*v) := Nat.pow_pos (by decide)
    omega
  unfold marked advance
  rw [Nat.testBit_two_pow_mul_add _ small]
  by_cases h : r ≤ v
  · have z : r-v = 0 := by omega
    by_cases h0 : r = 0
    · simp [h0, z]
    have lt : index r < 2*v := by unfold index; omega
    simp [z, lt, Nat.testBit_two_pow_sub_one]
  have ge : ¬index r < 2*v := by unfold index; omega
  have eq : index r - 2*v = index (r-v) := by unfold index; omega
  simp [ge, eq, show r ≠ 0 by omega, show r-v ≠ 0 by omega]

theorem marked_alternatives (w r : Nat) (fs : List Level) (hr : r ≠ 0) :
    marked (alternatives w fs) r ↔ ∃ f ∈ fs, marked w (r-f.v) := by
  induction fs with
  | nil => simp [alternatives, marked, hr]
  | cons f fs ih =>
    rw [alternatives, marked_or, marked_advance, ih]
    simp

theorem marked_select (h : Level) (x y r : Nat) (hp : r ≠ 0) (hr : r ≤ 512) :
    marked (select h x y) r ↔
      if h.policy.testBit (index r) then marked x r
      else if (h.policy >>> 1).testBit (index r) then marked y r else True := by
  unfold select
  dsimp only
  rw [marked_clip _ _ hr]
  cases hx : h.policy.testBit (index r) <;>
    cases hy : (h.policy >>> 1).testBit (index r) <;>
    simp [marked, hp, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hx, hy, full_bit hr]

theorem repeated (h : Level) (ts : List Level) (below : Nat → Nat)
    (d r : Nat) (hr : r ≤ 512) :
    marked (phase h ts below d).2 r ↔
      ∃ j ≤ d, marked (below (d-j)) (r-j*h.v) := by
  induction d generalizing r with
  | zero => simp [phase]
  | succ d ih =>
    change marked ((below (d+1) ||| advance (phase h ts below d).2 h.v) &&& full) r ↔ _
    rw [marked_clip _ _ hr, marked_or, marked_advance, ih _ (by omega)]
    constructor
    · rintro (a | ⟨j, hj, a⟩)
      · exact ⟨0, Nat.zero_le _, by simpa using a⟩
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_mul, Nat.add_comm (j*h.v), ← Nat.sub_sub]
        exact a
    · rintro ⟨j, hj, a⟩
      cases j with
      | zero => exact .inl (by simpa using a)
      | succ j =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_mul, Nat.add_comm (j*h.v), ← Nat.sub_sub] at a
        exact .inr ⟨j, by omega, a⟩

theorem live_cons (h : Level) (ts : List Level) (d r : Nat)
    (hp : r ≠ 0) (hr : r ≤ 512) :
    live (h::ts) d r ↔
      if h.policy.testBit (index r) then
        0 < d ∧ ∃ f ∈ h::ts, live (h::ts) (d-1) (r-f.v)
      else if (h.policy >>> 1).testBit (index r) then
        ∃ j ≤ d, live ts (d-j) (r-j*h.v)
      else True := by
  let x := if d = 0 then 0 else alternatives (support (h::ts) (d-1)) (h::ts)
  have eq : support (h::ts) d = select h x (phase h ts (support ts) d).2 := by
    cases d <;> rfl
  have one : marked x r ↔ 0 < d ∧ ∃ f ∈ h::ts, live (h::ts) (d-1) (r-f.v) := by
    by_cases hd : d = 0
    · simp [x, hd, marked, hp]
    simpa only [x, if_neg hd, Nat.pos_of_ne_zero hd, true_and, live] using
      marked_alternatives (support (h::ts) (d-1)) r (h::ts) hp
  unfold live
  rw [eq, marked_select _ _ _ _ hp hr, one, repeated _ _ _ _ _ hr]
  rfl

end WarmDemand2752
