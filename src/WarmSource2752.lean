import WarmBanks2752
import WarmCaps2752

namespace WarmSource2752
open WarmChain2752 WarmRaw2752 WarmBanks2752
open WarmFront2752 (Policy)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

structure Input where
  q : Nat
  word : Nat
  policy : Policy
  big : Bool

def pad (x : Input) (usual : Nat) :=
  if x.big then max 104 (32+6*(x.q-1)) else usual

def owner (m : Nat) :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

def isolated (v : Nat) : Bool := v == 4 || v == 8

def frontRoot (x : Input) (m k j : Nat) (far : Bool) : Nat :=
  if j < 4 then WarmCaps2752.start x.word x.q j k far
  else if m.testBit (j-4) then WarmCaps2752.invoice x.word x.q (j+25) x.q else 0

def backRoot (x : Input) (v l j : Nat) :=
  if v.testBit (j-8) then
    WarmCaps2752.invoice x.word x.q (j+25) (if isolated v then l else x.q)
  else 0

def left (x : Input) (m k : Nat) :=
  WarmFront2752.rows (pad x 170) x.policy (frontRoot x m k) (owner m)

def back (x : Input) (v l : Nat) :=
  WarmRear2752.batch (pad x 104) x.policy (backRoot x v l)

def right (x : Input) (v l : Nat) := stack (back x v l)

def checkLeft (x : Input) (D : Nat) (book : Book) (m k : Nat) :=
  [false,true].all fun far => valid (checkFront D) book
    (WarmFront2752.side (pad x 170) x.policy (frontRoot x m k) (owner m) far)

def checkRight (x : Input) (D : Nat) (book : Book) (v l : Nat) :=
  valid (checkRear D) book (back x v l)

def leftWord (x : Input) (D : Nat) (book : Book) (m k : Nat) :=
  WarmFront2752.result D (pad x 170) x.policy (frontRoot x m k) (owner m)
    (WarmBanks2752.read (fetchFront D) book)

def rightWord (x : Input) (D : Nat) (book : Book) (v l : Nat) :=
  fold (WarmRear2752.box D) D (WarmBanks2752.read (fetchRear D) book) (back x v l)

variable {x : Input} {m k v l D : Nat} {book : Book}

theorem front_le (x : Input) (m k j : Nat) (far : Bool) : frontRoot x m k j far ≤ 512 := by
  unfold frontRoot
  split
  · exact WarmCaps2752.start_le _ _ _ _ _
  split
  · exact WarmCaps2752.invoice_le _ _ _ _
  · decide

theorem back_le (x : Input) (v l j : Nat) : backRoot x v l j ≤ 512 := by
  unfold backRoot
  split
  · exact WarmCaps2752.invoice_le _ _ _ _
  · decide

theorem back_eq (hl : l ≤ x.q) (j : Nat) (hj : v.testBit (j-8) = true) :
    backRoot x v l j = WarmCaps2752.rear x.word x.q j (if isolated v then l else x.q) := by
  rw [backRoot,if_pos hj,WarmCaps2752.last _ _ (by split <;> omega)]

theorem left_eq (hq : x.q ≤ 28) (ok : checkLeft x D book m k = true)
    (n i : Nat) (hn : n ≤ D) (hi : i ≤ n) :
    WarmRead2752.entry (WarmFront2752.box D) (leftWord x D book m k) n 0 i =
      left x m k n 0 i := by
  have hp : pad x 170 ≤ 194 := by unfold pad; split <;> omega
  have ho : owner m < 4 := by unfold owner; (repeat' split) <;> decide
  exact WarmFront2752.price hp ho
    (fun far => banks (front_sound D) (List.all_eq_true.mp ok far (by cases far <;> simp)))
    n i hn hi

theorem right_eq (hq : x.q ≤ 28) (ok : checkRight x D book v l = true)
    (n s i : Nat) (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    WarmRead2752.entry (WarmRear2752.box D) (rightWord x D book v l) n s i =
      right x v l n s i := by
  have hp : pad x 104 ≤ 194 := by unfold pad; split <;> omega
  exact WarmRear2752.price hp (banks (rear_sound D) ok) n s i hn hs hi

end WarmSource2752
