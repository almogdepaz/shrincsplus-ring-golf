import WarmMemo2752

namespace WarmSweep2752
open WarmDemand2752 WarmMemo2752
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option Elab.async false

def terminal (fs : List Level) (r : Nat) : Bool :=
  if r = 0 then true else
  match fs with
  | [] => false
  | h::_ => !(h.policy.testBit (index r) || (h.policy >>> 1).testBit (index r))

def request (fs : List Level) (m : Memo) (r d : Nat) :=
  terminal fs r || covers fs m d r

def readWord (p : Nat) (fs : List Level) (m : Memo) (r d : Nat) :=
  if terminal fs r then 1 <<< (p*d) else
    match WarmMemo2752.find m r with
    | none => 0
    | some (k,w) => w >>> (p*(k-d))

structure View (fs : List Level) (D p : Nat) where
  word : Nat → Nat → Nat
  stopped : ∀ r d, r ≤ 512 → d ≤ D → terminal fs r = true → word r d = 1 <<< (p*d)
  zero : ∀ r d, r ≤ 512 → d ≤ D → ¬live fs d r → word r d = 0
  project : ∀ r d k, r ≤ 512 → d ≤ k → k ≤ D → word r k >>> (p*(k-d)) = word r d

variable {fs : List Level} {D p : Nat}

def sound (v : View fs D p) (r k w : Nat) := k ≤ D ∧ w = v.word r k

theorem read_eq (v : View fs D p) (m : Memo) (r d : Nat) (hr : r ≤ 512)
    (hd : d ≤ D) (hm : Good fs (sound v) m) (hc : request fs m r d = true) :
    readWord p fs m r d = v.word r d := by
  unfold readWord
  by_cases ht : terminal fs r = true
  · rw [if_pos ht, v.stopped r d hr hd ht]
  rw [if_neg ht]
  have hp : 0 < r := by
    by_cases e : r = 0
    · simp [terminal, e] at ht
    omega
  have ha : covers fs m d r = true := by
    rw [request, Bool.or_eq_true] at hc
    exact hc.resolve_left ht
  rcases resolve hm hp hr ha with ⟨e,dead⟩ | ⟨k,w,e,le,hk,hw⟩
  · rw [e, v.zero r d hr hd dead]
  · rw [e, hw]
    exact v.project r d k hr le hk

abbrev Test := Memo → Nat → Nat → Bool
abbrev Step := Memo → Nat → Nat → Nat

def accept (fs : List Level) (D : Nat) (test : Test) (m : Memo) (r d : Nat) :=
  decide (0 < r ∧ r ≤ 512 ∧ d ≤ D) &&
    (possible fs d r && (decide (terminal fs r ≠ true) && test m r d))

def sweep (fs : List Level) (D : Nat) (test : Test) (step : Step) (code : Nat) :
    Nat → Memo × Bool
  | 0 => (.empty,true)
  | n+1 =>
    let z := sweep fs D test step code n
    let a := (code >>> (14*n)) % 16384
    let r := a%512 + 1
    let d := a/512
    (store d (step z.1 r d) 9 (r-1) z.1, z.2 && accept fs D test z.1 r d)

def StepLaw (v : View fs D p) (test : Test) (step : Step) : Prop :=
  ∀ m r d, Good fs (sound v) m → 0 < r → r ≤ 512 → d ≤ D → live fs d r →
    terminal fs r ≠ true → test m r d = true → step m r d = v.word r d

theorem insert_good (v : View fs D p) (test : Test) (step : Step)
    (hs : StepLaw v test step) (m : Memo) (r d : Nat) (hm : Good fs (sound v) m)
    (ha : accept fs D test m r d = true) :
    Good fs (sound v) (store d (step m r d) 9 (r-1) m) := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, possible_eq] at ha
  obtain ⟨⟨hp,hr,hd⟩,hl,ht,hc⟩ := ha
  exact good_store hm hp hr hl ⟨hd,hs m r d hm hp hr hd hl ht hc⟩

theorem sweep_good (v : View fs D p) (test : Test) (step : Step)
    (hs : StepLaw v test step) (code n : Nat)
    (hc : (sweep fs D test step code n).2 = true) :
    Good fs (sound v) (sweep fs D test step code n).1 := by
  induction n with
  | zero => exact good_empty fs (sound v)
  | succ n ih =>
    rw [sweep] at hc ⊢
    simp only [Bool.and_eq_true] at hc
    exact insert_good v test step hs _ _ _ (ih hc.1) hc.2

end WarmSweep2752
