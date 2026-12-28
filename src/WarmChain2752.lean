import WarmRead2752
import WarmFeedBudget2752
import WarmShare2752

namespace WarmChain2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmSheet2752 WarmFeed2752
open WarmForward2752 WarmCompose2752 WarmFeedBudget2752 WarmRead2752
open WarmSlot2752 (menu)
open WarmMenuFields2752 (slots charge)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

structure Slot where
  j : Nat
  far : Bool
  mode : Mode
  policy : Nat → Nat
  root : Nat

def fees (s : Slot) := menu s.j s.far s.policy

def stack : List Slot → Rows
  | [] => unit
  | s::ss => out s.mode (stack ss) (fees s) s.root

def budget : List Slot → Nat × Bool
  | [] => (1024,true)
  | s::ss => charge s.j s.far (budget ss)

def Ready (b : Nat) (s : Slot) :=
  (s.j,s.far) ∈ slots ∧ s.mode.pad ≤ 194 ∧ WarmMenuFields2752.radix s.j = 2^b

def Good (b : Nat) (ss : List Slot) : Prop :=
  (∀ s ∈ ss, Ready b s) ∧ (budget ss).2 = true ∧ (budget ss).1 < 16384

variable {b D : Nat} {g : Layout} {s : Slot} {ss : List Slot}

theorem charge_mono (j : Nat) (far : Bool) (a : Nat × Bool)
    (h : (charge j far a).2 = true) :
    a.2 = true ∧ a.1 ≤ (charge j far a).1 := by
  unfold WarmMenuFields2752.charge at *
  generalize WarmMenuFields2752.masses j far = ms at *
  induction ms generalizing a with
  | nil => exact ⟨h,Nat.le_refl _⟩
  | cons m ms ih =>
    rw [List.foldl_cons] at h ⊢
    obtain ⟨e,p⟩ := ih _ h
    simp only [WarmMenuFields2752.advance,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨e.1,Nat.le_trans e.2.1 p⟩

theorem tail (h : Good b (s::ss)) : Good b ss := by
  have p := charge_mono s.j s.far (budget ss) h.2.1
  exact ⟨fun t ht => h.1 t (List.mem_cons_of_mem _ ht),p.1,Nat.lt_of_le_of_lt p.2 h.2.2⟩

theorem bound (h : Good b ss) : Bound (2^b) (budget ss).1 (stack ss) := by
  induction ss with
  | nil => exact fun n => WarmBound2752.one _ _ n (Nat.le_refl _)
  | cons s ss ih =>
    have ht := tail h
    obtain ⟨hs,hx,e⟩ := h.1 s (by simp)
    have z : budget ss = ((budget ss).1,true) := Prod.ext rfl ht.2.1
    have a := ih ht
    rw [← e] at a ⊢
    have ok := h.2.1
    rw [budget,z] at ok
    rw [budget,z]
    exact slot hs hx a ok s.policy s.root

theorem supported (ss : List Slot) : ∀ n, WarmExtent2752.Fits false n (stack ss n) := by
  induction ss with
  | nil => exact fun _ => WarmExtent2752.singleton
  | cons s ss ih =>
    have p : ∀ f ∈ fees s, WarmExtent2752.Allowed false f := fun _ _ h => by cases h
    exact fun n => WarmShare2752.within (x := s.mode) p ih n s.root

def single (g : Layout) (D : Nat) (s : Slot) (x : Mode) :=
  eval g (WarmChoice2752.atR (raw x (fees s)) s.root) D

def active (ss : List Slot) := ss.any fun s => s.root != 0

def fold (g : Layout) (D : Nat) (fetch : Slot → Mode → Nat) : List Slot → Nat
  | [] => 1
  | s::ss =>
    if s.root = 0 then fold g D fetch ss else
    if active ss then product g D (fold g D fetch ss) (fetch s s.mode) (fetch s (ordinary s.mode))
    else fetch s s.mode

def Banks (g : Layout) (D : Nat) (fetch : Slot → Mode → Nat) : List Slot → Prop
  | [] => True
  | s::ss =>
    (s.root ≠ 0 → fetch s s.mode = single g D s s.mode ∧
      (active ss = true → fetch s (ordinary s.mode) = single g D s (ordinary s.mode))) ∧
    Banks g D fetch ss

def Fits (g : Layout) (D : Nat) (ss : List Slot) :=
  ∀ s ∈ ss, ∀ f ∈ fees s, Wide g D f

theorem out_zero (x : Mode) (u : Rows) (fs : List Level) : out x u fs 0 = u := by
  cases fs with
  | nil => rfl
  | cons h ts =>
    unfold out
    rw [feed,layer_eq,if_pos rfl]

theorem inactive (h : active ss ≠ true) : stack ss = unit := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have e : s.root = 0 := by
      by_cases e : s.root = 0
      · exact e
      simp [active,e] at h
    have t : active ss ≠ true := by simpa [active,e] using h
    rw [stack,e,out_zero,ih t]

theorem exact_fold (hg : 0 < size g) (width : g.bits = (32+b)*D+4) (h : Good b ss)
    (wide : Fits g D ss) {fetch : Slot → Mode → Nat} (ok : Banks g D fetch ss) :
    fold g D fetch ss = eval g (stack ss) D := by
  induction ss with
  | nil => exact (unit_eval g hg D).symm
  | cons s ss ih =>
    have ht := tail h
    have t := ih ht (fun a ha => wide a (List.mem_cons_of_mem _ ha))
      ok.2
    rw [fold,stack]
    split
    next e => rw [e,out_zero,t]
    next e =>
      obtain ⟨a,c⟩ := ok.1 e
      rw [a]
      split
      next hp =>
        rw [c hp,t]
        exact product_eq s.mode s.root hg (wide s (by simp))
          (fun n _ => supported ss n)
          (small (bound ht) ht.2.2 width) (small (bound h) h.2.2 width)
      next hp =>
        rw [inactive hp,out,feed_unit]
        rfl

end WarmChain2752
