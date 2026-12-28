import WarmPool2752

namespace WarmFee2752
open WarmBanks2752 (Book)
open WarmSource2752 WarmPool2752
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

structure Weights where
  choose : Nat → Nat → Nat
  fall : Nat → Nat → Nat
  factorial : Nat → Nat

structure Cell where
  m : Nat
  v : Nat
  k : Nat
  j : Nat
  b : Nat
  s : Nat
  p : Nat

def limit (q v live : Nat) :=
  if isolated v then
    min 11 (if live ≤ 5 then live else min q (if live ≤ 10 then 10 else live))
  else 0

def flag (a e : Nat) := decide (12 < a ∨ 12 < e)
def degree (x : Input) := if x.big then x.q else 12
def mode (x : Input) (a e : Nat) := { x with big := flag a e }

def fkey (x : Input) (c : Cell) := firstKey x (c.m%16)
def rkey (x : Input) (c : Cell) :=
  rearKey x c.s (c.v%16) (limit x.q (c.v%16) (c.j+c.b))

abbrev Rate := Input → Cell → Nat → Nat → Nat

def rawFront : Rate := fun x c => first x (fkey x c) c.k
def rawRear : Rate := fun x c => last x (rkey x c) c.s

def front (books : Bool → Book) : Rate := fun x c =>
  frontPrice x (degree x) (books x.big) (fkey x c) c.k
def rear (books : Bool → Book) : Rate := fun x c =>
  rearPrice x (degree x) (books x.big) (rkey x c) c.s

def checked (books : Bool → Book) (x : Input) (c : Cell) :=
  frontCheck x (degree x) (books x.big) (fkey x c) c.k &&
    rearCheck x (degree x) (books x.big) c.s (rkey x c)

def check (books : Bool → Book) (x : Input) (c : Cell) :=
  checked books {x with big := false} c &&
    (decide (c.s+c.p ≤ 12) || checked books {x with big := true} c)

def one (w : Weights) (A B : Rate) (x : Input) (c : Cell) (y r a h : Nat) :=
  let e := c.p-a+c.s+r
  let i := y-(h-r)
  let z := mode x a e
  if r ≤ h ∧ a ≤ c.p ∧ h-r ≤ y ∧ i ≤ e then
    (A z c a h * w.choose h r) * (B z c e i * w.fall (e-c.s) r)
  else 0

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def fee (w : Weights) (A B : Rate) (x : Input) (c : Cell) (y : Nat) :=
  total (fun r => total (fun a => total (fun h => one w A B x c y r a h)
    (a+1)) (c.p+1)) (c.p+1) * w.factorial c.p * 2048^(x.q-(c.s+c.p))

theorem total_eq {f g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

variable {books : Bool → Book} {x : Input} {c : Cell}

theorem region {a e : Nat} (ok : check books x c = true) (ha : a ≤ c.s+c.p) (he : e ≤ c.s+c.p)
    (hp : c.s+c.p ≤ x.q) :
    checked books (mode x a e) c = true ∧ a ≤ degree (mode x a e) ∧ e ≤ degree (mode x a e) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  by_cases high : 12 < a ∨ 12 < e
  · have h := ok.2.resolve_left (by omega)
    simp [mode,flag,high,h,degree] <;> omega
  · have t := ok.1
    simp [mode,flag,high,t,degree] <;> omega

theorem one_eq (w : Weights) (hq : x.q ≤ 28) (hp : c.s+c.p ≤ x.q)
    (ok : check books x c = true) (y r a h : Nat) (hh : h ≤ a) :
    one w (front books) (rear books) x c y r a h = one w rawFront rawRear x c y r a h := by
  simp only [one]
  split
  next guard =>
    let e := c.p-a+c.s+r
    let z := mode x a e
    obtain ⟨ck,ha,he⟩ := region (a := a) (e := e) ok (by omega) (by unfold e; omega) hp
    simp only [checked,Bool.and_eq_true] at ck
    have f : front books z c a h = rawFront z c a h := front_eq hq ck.1 ha hh
    have g : rear books z c e (y-(h-r)) = rawRear z c e (y-(h-r)) :=
      rear_eq hq ck.2 he (by unfold e; omega) guard.2.2.2
    dsimp only [z,e] at f g
    rw [f,g]
  next => rfl

theorem fee_eq (w : Weights) (hq : x.q ≤ 28) (hp : c.s+c.p ≤ x.q)
    (ok : check books x c = true) (y : Nat) :
    fee w (front books) (rear books) x c y = fee w rawFront rawRear x c y := by
  unfold fee
  congr 2
  apply total_eq
  intro r _
  apply total_eq
  intro a _
  apply total_eq
  intro h hh
  exact one_eq w hq hp ok y r a h (by omega)

end WarmFee2752
