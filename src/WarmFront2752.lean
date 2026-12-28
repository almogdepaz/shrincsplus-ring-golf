import WarmAnchor2752

namespace WarmFront2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmSheet2752 WarmChain2752
open WarmForward2752 WarmRead2752 WarmAnchor2752
open WarmMenuFields2752 (slots charge)
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

abbrev Key := Nat × Bool
abbrev Policy := Nat → Nat → Nat
abbrev Roots := Nat → Bool → Nat

def box (D : Nat) : Layout := ⟨51*D+4,1,D+1,1,D+1,false,false⟩

def keys (d : Nat) (far : Bool) : List Key :=
  (d,far)::(([5,6,7].filter (fun j => d+4 < j)).map fun j => (j,false))

def item (p : Nat) (policy : Policy) (roots : Roots) (k : Key) : Slot :=
  ⟨k.1,k.2,⟨p,false⟩,policy k.1,roots k.1 k.2⟩

def side (p : Nat) (policy : Policy) (roots : Roots) (d : Nat) (far : Bool) :=
  (keys d far).map (item p policy roots)

def cost : List Key → Nat × Bool
  | [] => (1024,true)
  | k::ks => charge k.1 k.2 (cost ks)

def limit (d : Nat) := [9816,5582,3173,1803].getD d 0

def valid (d : Nat) :=
  let x := cost (keys d false)
  let y := cost (keys d true)
  let t := limit d
  let B := 2^19
  x.2 && y.2 && decide (x.1 ≤ t ∧ t < 16384 ∧ y.1 < 16384 ∧
    x.1*B+y.1*1026 ≤ t*B)

theorem verified : [0,1,2,3].all valid = true := by decide +kernel

variable {p d D : Nat} {policy : Policy} {roots : Roots}

theorem costs (p : Nat) (policy : Policy) (roots : Roots) (ks : List Key) :
    budget (ks.map (item p policy roots)) = cost ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [List.map_cons,budget,ih,cost]; rfl

theorem bounds (hd : d < 4) :
    let x := cost (keys d false)
    let y := cost (keys d true)
    x.2 = true ∧ y.2 = true ∧ x.1 ≤ limit d ∧ limit d < 16384 ∧ y.1 < 16384 ∧
      x.1*2^19+y.1*1026 ≤ limit d*2^19 := by
  have v := List.all_eq_true.mp verified d (by simp; omega)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨v.1.1,v.1.2,v.2⟩

theorem key_ok (hd : d < 4) (far : Bool) (k : Key) (hk : k ∈ keys d far) :
    k ∈ slots ∧ k.1 < 8 := by
  have t : ∀ d ∈ [0,1,2,3], ∀ b ∈ [true,false],
      ∀ k ∈ keys d b, k ∈ slots ∧ k.1 < 8 := by decide +kernel
  exact t d (by simp; omega) far (by cases far <;> simp) k hk

theorem ready (hp : p ≤ 194) (hd : d < 4) (far : Bool) :
    Good 19 (side p policy roots d far) := by
  unfold side
  constructor
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,b⟩ := key_ok hd far k hk
    exact ⟨a,hp,if_pos b⟩
  · rw [costs]
    obtain ⟨a,b,c,e,f,_⟩ := bounds hd
    cases far
    · exact ⟨a,Nat.lt_of_le_of_lt c e⟩
    · exact ⟨b,f⟩

theorem unmarked (hd : d < 4) (far : Bool) {s : Slot} (hs : s ∈ side p policy roots d far)
    {f : Level} (hf : f ∈ fees s) : f.c = 0 ∧ f.e = 0 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
  have a : ∀ k ∈ slots, k.1 < 8 → ∀ v ∈ WarmMenuFields2752.levels k.1,
      let f := WarmMenuFields2752.fields k.1 k.2 v
      f.c = 0 ∧ f.e = 0 := by decide +kernel
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  exact a k (key_ok hd far k hk).1 (key_ok hd far k hk).2 v hv

theorem wide (hd : d < 4) (far : Bool) : Fits (box D) D (side p policy roots d far) := by
  intro s hs f hf
  exact ⟨Nat.lt_succ_self _,Or.inr ⟨rfl,unmarked hd far hs hf⟩⟩

def rows (p : Nat) (policy : Policy) (roots : Roots) (d : Nat) :=
  joint (stack (side p policy roots d false)) (stack (side p policy roots d true))

theorem growth (hp : p ≤ 194) (hd : d < 4) :
    WarmFeedBudget2752.Bound (2^19) (limit d) (rows p policy roots d) := by
  have a := bound (ready (policy := policy) (roots := roots) hp hd false)
  have b := bound (ready (policy := policy) (roots := roots) hp hd true)
  unfold side at a b
  rw [costs] at a b
  obtain ⟨_,_,c,_,_,f⟩ := bounds hd
  exact joint_bound a b c f

def result (D p : Nat) (policy : Policy) (roots : Roots) (d : Nat)
    (fetch : Slot → Mode → Nat) :=
  joinWord (box D) D (fold (box D) D fetch (side p policy roots d false))
    (fold (box D) D fetch (side p policy roots d true))

theorem price (hp : p ≤ 194) (hd : d < 4) {fetch : Slot → Mode → Nat}
    (ok : ∀ far, Banks (box D) D fetch (side p policy roots d far))
    (n i : Nat) (hn : n ≤ D) (hi : i ≤ n) :
    entry (box D) (result D p policy roots d fetch) n 0 i = rows p policy roots d n 0 i := by
  have e : (box D).bits = (32+19)*D+4 := rfl
  have h : 0 < size (box D) := by simp [size,box]
  have a := WarmFeedBudget2752.small (growth (policy := policy) (roots := roots) hp hd)
    (bounds hd).2.2.2.1 e
  have w : Wide (box D) D anchor := ⟨Nat.lt_succ_self _,Or.inr ⟨rfl,rfl,rfl⟩⟩
  rw [result,exact_fold h e (ready hp hd false) (wide hd false) (ok false),
    exact_fold h e (ready hp hd true) (wide hd true) (ok true),
    joint_eq w (fun n _ => supported _ n) a]
  exact read_eval a hn 0 i (Nat.zero_le _) hi (Nat.lt_succ_self _) (show i < D+1 by omega)

end WarmFront2752
