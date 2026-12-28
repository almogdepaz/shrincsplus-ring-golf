import WarmChain2752

namespace WarmRear2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmChain2752 WarmRead2752
open WarmMenuFields2752 (slots)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

def box (D : Nat) : Layout :=
  ⟨53*D+4,D+1,D+1,D+1,D+1,false,false⟩

def item (p : Nat) (policy : Nat → Nat → Nat) (roots : Nat → Nat) (j : Nat) : Slot :=
  ⟨j,false,⟨p,true⟩,policy j,roots j⟩

def batch (p : Nat) (policy : Nat → Nat → Nat) (roots : Nat → Nat) :=
  [8,9,10,11].map (item p policy roots)

variable {p D : Nat} {policy : Nat → Nat → Nat} {roots : Nat → Nat}

theorem rear_budget (p : Nat) (policy : Nat → Nat → Nat) (roots : Nat → Nat) :
    budget (batch p policy roots) = (7956,true) := by
  simp only [batch,item,List.map_cons,List.map_nil,budget]
  have e : WarmMenuFields2752.rear = (7956,true) := congrArg Prod.snd WarmMenuFields2752.budget
  simp only [WarmMenuFields2752.rear,List.foldl_cons,List.foldl_nil] at e
  exact e

theorem ready (hp : p ≤ 194) : Good 21 (batch p policy roots) := by
  constructor
  · intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    have e : ∀ j ∈ [8,9,10,11], (j,false) ∈ slots ∧ WarmMenuFields2752.radix j = 2^21 :=
      by decide +kernel
    exact ⟨(e j hj).1,hp,(e j hj).2⟩
  · rw [rear_budget]
    decide

theorem wide (D : Nat) (ss : List Slot) : Fits (box D) D ss := by
  intro s hs f hf
  exact ⟨Nat.lt_succ_self _,Or.inl (Nat.lt_succ_self _)⟩

theorem price (hp : p ≤ 194) {fetch : Slot → Mode → Nat}
    (ok : Banks (box D) D fetch (batch p policy roots))
    (n s i : Nat) (hn : n ≤ D) (hs : s ≤ n) (hi : i ≤ n) :
    entry (box D) (fold (box D) D fetch (batch p policy roots)) n s i =
      stack (batch p policy roots) n s i := by
  have h : Good 21 (batch p policy roots) := ready hp
  have e : (box D).bits = (32+21)*D+4 := rfl
  have z : 0 < size (box D) := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  rw [exact_fold z e h (wide _ _) ok]
  exact read_eval (WarmFeedBudget2752.small (bound h) h.2.2 e) hn s i hs hi
    (show s < D+1 by omega) (show i < D+1 by omega)

end WarmRear2752
