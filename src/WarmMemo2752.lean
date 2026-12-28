import WarmPath2752

namespace WarmMemo2752
open WarmDemand2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

inductive Memo where
  | empty
  | entry (degree word : Nat)
  | branch (lo hi : Memo)

def low : Memo → Memo
  | .branch x _ => x
  | _ => .empty

def high : Memo → Memo
  | .branch _ y => y
  | _ => .empty

def store (d w : Nat) : Nat → Nat → Memo → Memo
  | 0, _, _ => .entry d w
  | n+1, k, m =>
    if k % 2 = 0 then .branch (store d w n (k/2) (low m)) (high m)
    else .branch (low m) (store d w n (k/2) (high m))

def lookup : Nat → Nat → Memo → Option (Nat × Nat)
  | 0, _, .entry d w => some (d,w)
  | 0, _, _ => none
  | n+1, k, m => lookup n (k/2) (if k % 2 = 0 then low m else high m)

theorem lookup_empty (n k : Nat) : lookup n k .empty = none := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [lookup, low, high, ih]

theorem lookup_store (d w n i j : Nat) (m : Memo) (hi : i < 2^n) (hj : j < 2^n) :
    lookup n i (store d w n j m) =
      if i = j then some (d,w) else lookup n i m := by
  induction n generalizing i j m with
  | zero =>
    rw [Nat.pow_zero] at hi hj
    rw [if_pos (by omega : i = j)]
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hi hj
    have a : i/2 < 2^n := by omega
    have b : j/2 < 2^n := by omega
    by_cases x : i%2 = 0 <;> by_cases y : j%2 = 0
    · have eq : (i/2 = j/2) = (i = j) := propext (by omega)
      simp only [store, lookup, if_pos x, if_pos y, low, ih _ _ _ a b, eq]
    · have ne : i ≠ j := by omega
      simp only [store, lookup, if_pos x, if_neg y, low, if_neg ne]
    · have ne : i ≠ j := by omega
      simp only [store, lookup, if_neg x, if_pos y, high, if_neg ne]
    · have eq : (i/2 = j/2) = (i = j) := propext (by omega)
      simp only [store, lookup, if_neg x, if_neg y, high, ih _ _ _ a b, eq]

def find (m : Memo) (r : Nat) := lookup 9 (r-1) m

def Good (fs : List Level) (sound : Nat → Nat → Nat → Prop) (m : Memo) : Prop :=
  ∀ r k w, 0 < r → r ≤ 512 → find m r = some (k,w) → live fs k r ∧ sound r k w

theorem good_empty (fs : List Level) (sound : Nat → Nat → Nat → Prop) :
    Good fs sound .empty := by
  intro r k w _ _ e
  rw [find, lookup_empty] at e
  contradiction

theorem good_store {fs : List Level} {sound : Nat → Nat → Nat → Prop} {m : Memo}
    (h : Good fs sound m) {r k w : Nat} (hp : 0 < r) (hr : r ≤ 512)
    (hl : live fs k r) (hs : sound r k w) :
    Good fs sound (store k w 9 (r-1) m) := by
  intro u d x hpos hu e
  have a : u-1 < 2^9 := by omega
  have b : r-1 < 2^9 := by omega
  rw [find, lookup_store _ _ _ _ _ _ a b] at e
  by_cases eq : u = r
  · subst u
    rw [if_pos rfl] at e
    cases e
    exact ⟨hl,hs⟩
  rw [if_neg (by omega : u-1 ≠ r-1)] at e
  exact h u d x hpos hu e

def possible (fs : List Level) (d r : Nat) : Bool :=
  r == 0 || (support fs d).testBit (index r)

theorem possible_eq (fs : List Level) (d r : Nat) :
    possible fs d r = true ↔ live fs d r := by
  simp [possible, live, marked]

def covers (fs : List Level) (m : Memo) (d r : Nat) : Bool :=
  if possible fs d r then
    match find m r with
    | none => false
    | some (k,_) => decide (d ≤ k)
  else true

theorem resolve {fs : List Level} {sound : Nat → Nat → Nat → Prop} {m : Memo}
    (h : Good fs sound m) {d r : Nat} (hp : 0 < r) (hr : r ≤ 512)
    (hc : covers fs m d r = true) :
    (find m r = none ∧ ¬live fs d r) ∨
      ∃ k w, find m r = some (k,w) ∧ d ≤ k ∧ sound r k w := by
  cases e : find m r with
  | none =>
    refine .inl ⟨rfl, ?_⟩
    intro hl
    have p := (possible_eq fs d r).mpr hl
    simp [covers, p, e] at hc
  | some pair =>
    obtain ⟨k,w⟩ := pair
    obtain ⟨hl,hs⟩ := h r k w hp hr e
    refine .inr ⟨k,w,rfl,?_,hs⟩
    by_cases a : d ≤ k
    · exact a
    have p := (possible_eq fs d r).mpr (WarmPath2752.mono hr (by omega : k ≤ d) hl)
    simp [covers, p, e, a] at hc

end WarmMemo2752
