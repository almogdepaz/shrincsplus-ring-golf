import WarmBound2752
import WarmMenuFields2752

namespace WarmSlot2752
open WarmDemand2752 WarmRaw2752 WarmTotal2752 WarmBound2752
open WarmMenuFields2752 (fields levels slots radix advance charge)
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

def field (s : Nat) (far : Bool) (policy : Nat → Nat) (v : Nat) : Level :=
  let f := fields s far v
  ⟨v,f.a,f.b,f.c,f.e,policy v⟩

def menu (s : Nat) (far : Bool) (policy : Nat → Nat) :=
  (levels s).map (field s far policy)

def run (B : Nat) (fs : List Level) :=
  (fs.map cost).reverse.foldl (advance B) (1024,true)

theorem run_cons (B : Nat) (h : Level) (ts : List Level) :
    run B (h::ts) = advance B (run B ts) (cost h) := by
  simp [run, List.reverse_cons, List.foldl_append]

theorem sound (B : Nat) (fs : List Level) (hs : (fs.map cost).sum ≤ B)
    (ok : (run B fs).2 = true) : Budgets B fs (run B fs).1 := by
  induction fs with
  | nil => exact .nil
  | cons h ts ih =>
    have ht : (ts.map cost).sum ≤ B := by
      simp only [List.map_cons, List.sum_cons] at hs
      omega
    rw [run_cons] at ok ⊢
    simp only [WarmMenuFields2752.advance, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .cons (ih ht ok.1) ok.2.1 ok.2.2 hs

def result (s : Nat) (far : Bool) := charge s far (1024,true)

theorem run_eq (s : Nat) (far : Bool) (policy : Nat → Nat) :
    run (radix s) (menu s far policy) = result s far := by
  unfold run menu result WarmMenuFields2752.charge WarmMenuFields2752.masses
  rw [List.map_map, ← List.map_reverse]
  rfl

theorem reverse_sum (xs : List Nat) : xs.reverse.sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.sum_append, List.sum_cons, List.sum_nil, ih]
    omega

theorem sum_eq (s : Nat) (far : Bool) (policy : Nat → Nat) :
    ((menu s far policy).map cost).sum = (WarmMenuFields2752.masses s far).sum := by
  unfold menu WarmMenuFields2752.masses
  rw [List.map_map, List.map_reverse, reverse_sum]
  rfl

theorem checked : (slots.all fun z =>
    let a := result z.1 z.2
    a.2 && decide (a.1 < 16384)) = true := by decide +kernel

theorem certified {s : Nat} {far : Bool} (hs : (s,far) ∈ slots) (policy : Nat → Nat) :
    Budgets (radix s) (menu s far policy) (result s far).1 ∧
    (result s far).1 < 16384 := by
  have a := WarmMenuFields2752.valid_of_mem hs
  simp only [WarmMenuFields2752.valid, Bool.and_eq_true, decide_eq_true_eq] at a
  have b := List.all_eq_true.mp checked (s,far) hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  refine ⟨?_, b.2⟩
  rw [← run_eq s far policy]
  apply sound
  · rw [sum_eq]
    exact a.2
  · rw [run_eq]
    exact b.1

def extra (s : Nat) := if s < 8 then 19 else 21

theorem slot_bound {s D : Nat} {far : Bool} {x : Mode} {g : WarmSheet2752.Layout}
    (hs : (s,far) ∈ slots) (policy : Nat → Nat) (hx : x.pad ≤ 194)
    (hg : g.bits = (32+extra s)*D+4) :
    WarmSheet2752.Bounded g x (menu s far policy) D := by
  obtain ⟨hb,hk⟩ := certified hs policy
  have e : radix s = 2^(extra s) := by
    unfold WarmMenuFields2752.radix extra
    split <;> rfl
  rw [e] at hb
  exact bounded hx hb hk hg

end WarmSlot2752
