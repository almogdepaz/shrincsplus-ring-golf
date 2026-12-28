import WarmSource2752

namespace WarmPool2752
open WarmSource2752
open WarmBanks2752 (Book)
open WarmRead2752 (entry)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Key := Nat × Nat

def card (m : Nat) := ((List.range 4).filter fun i => m.testBit i).length

def firstKey (x : Input) (m : Nat) :=
  if 13 ≤ x.q ∧ x.big then card m
  else if card m = 3 then (if m.testBit 0 then 7 else 14)
  else m

def band (n : Nat) := if n ≤ 5 then n else if n = 10 then 6 else 7

def special (v n : Nat) :=
  ((List.range 3).filter fun i => (band n).testBit i).length + if v.testBit 3 then 1 else 0

def rearKey (x : Input) (s v n : Nat) : Key :=
  if 13 ≤ x.q ∧ (x.big ∨ 4 ≤ s) then
    if isolated v then
      let h := n%12
      if h ≤ 5 ∨ h = 10 ∨ h = 11 then (1,special v h) else (h+2,special v h)
    else (0,card v)
  else (n,v)

def firstGroup (x : Input) (f : Nat) :=
  (List.range 16).filter fun m => firstKey x m == f

def rearGroup (x : Input) (s : Nat) (key : Key) :=
  (List.range 16).flatMap fun v =>
    ((if isolated v then List.range 12 else [0]).filter fun n => rearKey x s v n == key).map
      fun n => (v,n)

def sup {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => max (f a) (sup f as)

theorem le_sup {α : Type} (f : α → Nat) {a : α} {as : List α} (h : a ∈ as) :
    f a ≤ sup f as := by
  induction as with
  | nil => cases h
  | cons b bs ih =>
    rw [sup]
    rcases List.mem_cons.mp h with e|h
    · rw [e]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem sup_le {α : Type} (f : α → Nat) {as : List α} {k : Nat} (h : ∀ a ∈ as, f a ≤ k) :
    sup f as ≤ k := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    rw [sup]
    exact Nat.max_le.mpr ⟨h b (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

theorem sup_checked {α : Type} (f g : α → Nat) (ok : α → Bool) (as : List α)
    (h : as.all ok = true) (eq : ∀ a, ok a = true → f a = g a) : sup f as = sup g as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [sup,sup,eq a h.1,ih h.2]

def raised (x : Input) (n a : Nat) := a <<< (42*(x.q-n))

theorem monotone (x : Input) (n : Nat) {a b : Nat} (h : a ≤ b) :
    raised x n a ≤ raised x n b := by
  unfold raised
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_right _ h

def first (x : Input) (f k n i : Nat) :=
  raised x n (sup (fun m => left x m k n 0 i) (firstGroup x f))

def last (x : Input) (key : Key) (s n i : Nat) :=
  raised x n (sup (fun p : Key => right x p.1 p.2 n s i) (rearGroup x s key))

def frontCheck (x : Input) (D : Nat) (book : Book) (f k : Nat) :=
  (firstGroup x f).all fun m => checkLeft x D book m k

def rearCheck (x : Input) (D : Nat) (book : Book) (s : Nat) (key : Key) :=
  (rearGroup x s key).all fun p => checkRight x D book p.1 p.2

def frontPrice (x : Input) (D : Nat) (book : Book) (f k n i : Nat) :=
  raised x n (sup (fun m => entry (WarmFront2752.box D) (leftWord x D book m k) n 0 i)
    (firstGroup x f))

def rearPrice (x : Input) (D : Nat) (book : Book) (key : Key) (s n i : Nat) :=
  raised x n (sup (fun p : Key => entry (WarmRear2752.box D)
    (rightWord x D book p.1 p.2) n s i) (rearGroup x s key))

variable {x : Input} {D f k s n i m v l : Nat} {book : Book} {key : Key}

theorem front_eq (hq : x.q ≤ 28) (ok : frontCheck x D book f k = true)
    (hn : n ≤ D) (hi : i ≤ n) : frontPrice x D book f k n i = first x f k n i :=
  congrArg (raised x n) (sup_checked _ _ (fun m => checkLeft x D book m k) _ ok
    (fun _ a => left_eq hq a n i hn hi))

theorem rear_eq (hq : x.q ≤ 28) (ok : rearCheck x D book s key = true)
    (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) : rearPrice x D book key s n i = last x key s n i :=
  congrArg (raised x n) (sup_checked _ _ (fun p : Key => checkRight x D book p.1 p.2) _ ok
    (fun _ a => right_eq hq a n s i hn hs hi))

theorem front_le (x : Input) (hm : m < 16) (k n i : Nat) :
    raised x n (left x m k n 0 i) ≤ first x (firstKey x m) k n i := by
  apply monotone
  exact le_sup (fun a => left x a k n 0 i) (a := m) (by simp [firstGroup,hm])

theorem rear_le (x : Input) (hv : v < 16) (hl : l < 12) (live : isolated v = true ∨ l = 0)
    (s n i : Nat) : raised x n (right x v l n s i) ≤ last x (rearKey x s v l) s n i := by
  apply monotone
  apply le_sup (fun p : Key => right x p.1 p.2 n s i) (a := (v,l))
  apply List.mem_flatMap.mpr
  refine ⟨v,List.mem_range.mpr hv,?_⟩
  apply List.mem_map.mpr
  refine ⟨l,List.mem_filter.mpr ⟨?_,by simp⟩,rfl⟩
  split
  · exact List.mem_range.mpr hl
  next h => simp [live.resolve_left h]

end WarmPool2752
