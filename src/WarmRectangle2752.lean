import WarmRound2752

namespace WarmRectangle2752
open WarmFee2752 WarmSource2752
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem zeros (f : Nat → Nat) (n : Nat) (h : ∀ i < n, f i = 0) :
    total f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem plus (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; ac_rfl

theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun y => total (f y) m) n =
    total (fun r => total (fun y => f y r) n) m := by
  induction m with
  | zero => exact zeros _ _ (fun _ _ => rfl)
  | succ m ih => simp only [total, plus, ih]

theorem skip (f : Nat → Nat) (r n : Nat) (h : ∀ i < r, f i = 0) :
    total f (r+n) = total (fun i => f (r+i)) n := by
  induction n with
  | zero => exact zeros f r h
  | succ n ih => rw [← Nat.add_assoc,total,ih,total]

theorem short (f : Nat → Nat) (a n : Nat) (h : a ≤ n) (off : ∀ i, a ≤ i → f i = 0) :
    total f n = total f a := by
  induction n with
  | zero => rw [show a = 0 by omega]
  | succ n ih =>
    by_cases e : a = n+1
    · rw [e]
    rw [total,off n (by omega),Nat.add_zero,ih (by omega)]

abbrev Plane := Nat → Nat → Nat

def lane (w : Weights) (A B : Plane) (p y : Nat) :=
  total (fun a => total (fun r => total (fun i =>
    w.choose (r+i) r * w.fall (p-a+r) r *
      (if i ≤ y then A a (i+r) * B (p-a+r) (y-i) else 0))
        (a-r+1)) (a+1)) (p+1)

inductive Part where
  | low | highA | highB

def left (A : Rate) (x : Input) (c : Cell) (u : Part) : Plane := fun a h =>
  match u with
  | .low => if a ≤ 12 then A {x with big := false} c a h else 0
  | .highA => if 12 < a then A {x with big := true} c a h else 0
  | .highB => A {x with big := true} c a h

def right (B : Rate) (x : Input) (c : Cell) (u : Part) : Plane := fun t i =>
  let e := t+c.s
  if i ≤ e then
    match u with
    | .low => if e ≤ 12 then B {x with big := false} c e i else 0
    | .highA => if e ≤ 12 then B {x with big := true} c e i else 0
    | .highB => if 12 < e then B {x with big := true} c e i else 0
  else 0

def piece (w : Weights) (A B : Rate) (x : Input) (c : Cell) (y : Nat) (u : Part) :=
  lane w (left A x c u) (right B x c u) c.p y

theorem split_fee (w : Weights) (A B : Rate) (x : Input) (c : Cell) (y : Nat) :
    let f := piece w A B x c y
    fee w A B x c y = (f .low + f .highA + f .highB) *
      w.factorial c.p * 2048^(x.q-(c.s+c.p)) := by
  intro f
  unfold fee
  apply congrArg (fun z => z * w.factorial c.p * 2048^(x.q-(c.s+c.p)))
  rw [swap (fun r a => total (one w A B x c y r a) (a+1)) (c.p+1) (c.p+1)]
  simp only [f,piece,lane,← plus]
  apply total_eq
  intro a ha
  rw [short _ (a+1) (c.p+1) (by omega) (by
    intro r hr
    exact zeros _ _ (fun h hh => by simp [one,show ¬ r ≤ h by omega]))]
  apply total_eq
  intro r hr
  have eq := skip (one w A B x c y r a) r (a-r+1)
    (fun h hh => by simp [one,show ¬ r ≤ h by omega])
  rw [show r+(a-r+1) = a+1 by omega] at eq
  rw [eq]
  apply total_eq
  intro i _
  simp only [one,show c.p-a+c.s+r = c.p-a+r+c.s by omega,
    Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.le_add_right,
    show a ≤ c.p by omega,true_and, mode,flag,left,right]
  by_cases h : i ≤ y <;> by_cases k : y-i ≤ c.p-a+r+c.s <;>
    by_cases m : a ≤ 12 <;> by_cases n : c.p-a+r+c.s ≤ 12 <;>
    simp [h,k,m,n,← Nat.not_le,Nat.add_comm i r] <;> ac_rfl

end WarmRectangle2752
