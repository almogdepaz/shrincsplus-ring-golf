import WarmSweep2752

namespace WarmAction2752
open WarmDemand2752 WarmMemo2752 WarmSweep2752
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

structure Kernel where
  push : Level → Nat → Nat → Nat
  trim : Nat → Nat → Nat

def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fact j

def weight (j : Nat) :=
  let a := fact j
  ((1 <<< (32*j))+a-1)/a

def price (r v : Nat) := ((min r v <<< 32)+r-1)/r

def times (r v d : Nat) := List.range (1+min d ((r+v-1)/v))

def horner (x : Kernel) (h : Level) (d j : Nat) : List Nat → Nat
  | [] => 0
  | y::ys =>
    let z := horner x h d (j+1) ys
    x.trim (d-j) (x.push h (d-j-1) z + y*weight j)

abbrev Reader := Nat → Nat → Nat

def action (x : Kernel) (h : Level) (ts : List Level) (cur below : Reader)
    (r d : Nat) : Nat :=
  if h.policy.testBit (index r) then
    x.trim d ((h::ts).map fun f =>
      x.push f (d-1) (cur (r-f.v) (d-1)) * price r f.v).sum
  else
    horner x h d 0 ((times r h.v d).map fun j => below (r-j*h.v) (d-j))

def test (h : Level) (ts : List Level) (prev : Memo) : Test := fun m r d =>
  if h.policy.testBit (index r) then
    (h::ts).all fun f => request (h::ts) m (r-f.v) (d-1)
  else
    (times r h.v d).all fun j => request ts prev (r-j*h.v) (d-j)

def step (x : Kernel) (p : Nat) (h : Level) (ts : List Level) (prev : Memo) : Step :=
  fun m => action x h ts (readWord p (h::ts) m) (readWord p ts prev)

variable {D p : Nat} {h : Level} {ts : List Level}

def Recurrence (x : Kernel) (v : View (h::ts) D p) (u : View ts D p) : Prop :=
  ∀ r d, 0 < r → r ≤ 512 → d ≤ D → live (h::ts) d r → terminal (h::ts) r ≠ true →
    action x h ts v.word u.word r d = v.word r d

theorem step_law (x : Kernel) (v : View (h::ts) D p) (u : View ts D p)
    (recurs : Recurrence x v u) (prev : Memo) (hu : Good ts (sound u) prev) :
    StepLaw v (test h ts prev) (step x p h ts prev) := by
  intro m r d hm hp hr hd hl ht hc
  rw [← recurs r d hp hr hd hl ht]
  unfold step action
  unfold test at hc
  by_cases a : h.policy.testBit (index r) = true
  · rw [if_pos a] at hc
    rw [if_pos a, if_pos a]
    apply congrArg (x.trim d)
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    have e := read_eq v m (r-f.v) (d-1) (by omega) (by omega) hm
      (List.all_eq_true.mp hc f hf)
    rw [e]
  · rw [if_neg a] at hc
    rw [if_neg a, if_neg a]
    apply congrArg (horner x h d 0)
    apply List.map_congr_left
    intro j hj
    exact read_eq u prev (r-j*h.v) (d-j) (by omega) (by omega) hu
      (List.all_eq_true.mp hc j hj)

abbrev Plan := List (Nat × Nat)

def run (x : Kernel) (D p : Nat) : List Level → Plan → Memo × Bool
  | [], [] => (.empty,true)
  | [], _::_ => (.empty,false)
  | _::_, [] => (.empty,false)
  | h::ts, (n,code)::more =>
    let z := run x D p ts more
    let y := sweep (h::ts) D (test h ts z.1) (step x p h ts z.1) code n
    (y.1,z.2 && y.2)

inductive Admits (x : Kernel) : {fs : List Level} → View fs D p → Prop where
  | nil (u : View [] D p) : Admits x u
  | cons {h : Level} {ts : List Level} (v : View (h::ts) D p) (u : View ts D p)
      (recurs : Recurrence x v u) (tail : Admits x u) : Admits x v

theorem run_good (x : Kernel) {fs : List Level} (v : View fs D p)
    (valid : Admits x v) (plan : Plan) (ok : (run x D p fs plan).2 = true) :
    Good fs (sound v) (run x D p fs plan).1 := by
  induction valid generalizing plan with
  | nil u =>
    cases plan with
    | nil => exact good_empty _ _
    | cons => simp [run] at ok
  | @cons h ts v u recurs tail ih =>
    cases plan with
    | nil => simp [run] at ok
    | cons entry more =>
      obtain ⟨n,code⟩ := entry
      rw [run] at ok ⊢
      simp only [Bool.and_eq_true] at ok
      have hs := step_law x v u recurs (run x D p ts more).1 (ih more ok.1)
      exact sweep_good _ _ _ hs code n ok.2

theorem root_eq (x : Kernel) {fs : List Level} (v : View fs D p)
    (valid : Admits x v) (plan : Plan) (ok : (run x D p fs plan).2 = true)
    (r : Nat) (hr : r ≤ 512) (hc : request fs (run x D p fs plan).1 r D = true) :
    readWord p fs (run x D p fs plan).1 r D = v.word r D :=
  read_eq v _ r D hr (Nat.le_refl _) (run_good x v valid plan ok) hc

end WarmAction2752
