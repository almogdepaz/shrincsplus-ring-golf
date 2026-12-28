import WarmCook2752
import WarmPermit2752

namespace WarmCookFee2752
open WarmChain2752 WarmSource2752 WarmFee2752 WarmPool2752 WarmPermit2752
open WarmBanks2752 (Book)
open WarmPacked2752 (Rows)
set_option Elab.async false
set_option maxHeartbeats 2000000

def schedule : List Slot → Rows
  | [] => WarmRaw2752.unit
  | s::ss => WarmCook2752.cook s.mode (schedule ss) 521 (fees s) s.root

theorem schedule_eq (ss : List Slot) (small : ∀ s ∈ ss, s.root ≤ 512) :
    schedule ss = stack ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [schedule,stack,ih (fun t ht => small t (List.mem_cons_of_mem _ ht))]
    refine WarmCook2752.depth _ _ _ _ ?_ ?_ (small s (by simp))
    · intro f hf
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      change 0 < v
      unfold WarmMenuFields2752.levels at hv
      split at hv
      · simp at hv; omega
      · split at hv <;> simp at hv <;> omega
    · simp only [fees,WarmSlot2752.menu,List.length_map,WarmMenuFields2752.levels]
      split
      · decide
      · split <;> decide

def start (x : Input) (m k : Nat) (far : Bool) :=
  WarmFront2752.side (pad x 170) x.policy (frontRoot x m k) (owner m) far

theorem first (x : Input) (m k : Nat) (far : Bool) :
    schedule (start x m k far) = stack (start x m k far) := by
  apply schedule_eq
  intro s hs
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
  exact front_le x m k t.1 t.2

theorem last (x : Input) (v l : Nat) :
    schedule (back x v l) = stack (back x v l) := by
  apply schedule_eq
  intro s hs
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  exact back_le x v l j

def frontRate : Rate := fun x c a h =>
  let sides := fun far => schedule (start x (c.m%16) c.k far)
  raised x a (WarmAnchor2752.joint (sides false) (sides true) a 0 h)

def rearRate : Rate := fun x c e i =>
  raised x e (schedule (back x (c.v%16) (limit x.q (c.v%16) (c.j+c.b))) e c.s i)

theorem front_eq : frontRate = individualFront := by
  funext x c a h
  simp only [frontRate,first]
  rfl

theorem rear_eq : rearRate = individualRear := by
  funext x c e i
  simp only [rearRate,last]
  rfl

theorem paid (w : Weights) (x : Input) (c : Cell) (hs : c.j+c.s ≤ c.k)
    (hp : c.k+c.p ≤ x.q) (hq : x.q ≤ 28) {books : Bool → Book}
    (ok : check books x c = true) (y : Nat) :
    fee w frontRate rearRate x c y ≤ WarmRegion2752.price w books x c y := by
  rw [front_eq,rear_eq]
  exact book_bound w (individual x c) hs hp hq ok y

end WarmCookFee2752
