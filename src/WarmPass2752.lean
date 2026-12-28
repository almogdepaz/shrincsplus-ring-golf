import WarmJoin2752
import WarmMask2752
import WarmSlot2752

namespace WarmPass2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmClip2752 WarmPush2752
open WarmChoice2752 WarmJoin2752 WarmSweep2752 WarmQuadrant2752
open WarmSlot2752 (menu field extra result)
open WarmMenuFields2752 (slots levels fields)
open WarmAction2752 (Plan run)
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

def front (D : Nat) : Layout := ⟨51*D+4,1,D+1,1,D+1,false,false⟩
def rear (D : Nat) (a b : Bool) : Layout :=
  ⟨53*D+4,D/2+2,D/2+2,D/2+1,D/2+1,a,b⟩

def bank (g : Layout) (x : Mode) (D : Nat) (fs : List Level) (plan : Plan) :=
  run (machine g x (WarmMask2752.trim g)) D (plane g) fs plan

def covered (g : Layout) (x : Mode) (D : Nat) (fs : List Level) (plan : Plan) (r : Nat) :=
  let z := bank g x D fs plan
  z.2 && request fs z.1 r D

def value (g : Layout) (x : Mode) (D : Nat) (fs : List Level) (plan : Plan) (r : Nat) :=
  readWord (plane g) fs (bank g x D fs plan).1 r D

def location (g : Layout) (D n s i : Nat) :=
  (D-n)*size g + (axis g.flipS n s*g.cols + axis g.flipH n i)

variable {g : Layout} {x : Mode} {D n r j : Nat} {far : Bool} {policy : Nat → Nat}
  {plan : Plan}

theorem selected (hs : (j,far) ∈ slots) (hg : Positive g) (hp : 0 < size g)
    (width : g.bits = (32+extra j)*D+4) (lo : 12 ≤ x.pad) (hi : x.pad ≤ 194)
    (safe : AllSafe g D (menu j far policy)) (hr : r ≤ 512)
    (ok : covered g x D (menu j far policy) plan r = true)
    (hn : n ≤ D) (s i : Nat) (a : s ≤ n) (b : i ≤ n)
    (c : axis g.flipS n s < g.keepS) (e : axis g.flipH n i < g.keepH)
    (h : g.keepH ≤ g.cols) (t : g.keepS ≤ g.rows) :
    read (value g x D (menu j far policy) plan r) g.bits (location g D n s i) =
      raw x (menu j far policy) n r s i := by
  obtain ⟨hb,hk⟩ := WarmSlot2752.certified hs policy
  have eq : WarmMenuFields2752.radix j = 2^(extra j) := by
    unfold WarmMenuFields2752.radix extra
    split <;> rfl
  rw [eq] at hb
  have setup : Setup g x D (extra j) (WarmMask2752.trim g) :=
    ⟨hg,hp,width,lo,hi,WarmMask2752.law g⟩
  simp only [covered,bank,Bool.and_eq_true] at ok
  unfold value bank
  rw [root setup safe hb hk plan ok.1 hr ok.2]
  exact quadrant (WarmSlot2752.slot_bound hs policy hi width) hr (Nat.le_refl _) hn s i a b c e h t

theorem no_mark : (slots.all fun z => decide (8 ≤ z.1) ||
    (levels z.1).all fun v =>
      let f := fields z.1 z.2 v
      decide (f.c = 0 ∧ f.e = 0)) = true := by decide +kernel

theorem early_safe (hs : (j,far) ∈ slots) (hj : j < 8) :
    AllSafe (front D) D (menu j far policy) := by
  intro f hf n hn
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  have a := List.all_eq_true.mp no_mark (j,far) hs
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := List.all_eq_true.mp (a.resolve_left (by omega)) v hv
  simp only [decide_eq_true_eq] at b
  exact ⟨Or.inr (show n+1 < D+1 by omega),Or.inr ⟨rfl,b⟩⟩

theorem early (hs : (j,far) ∈ slots) (hj : j < 8) (lo : 12 ≤ x.pad) (hi : x.pad ≤ 194)
    (hr : r ≤ 512) (ok : covered (front D) x D (menu j far policy) plan r = true)
    (hn : n ≤ D) (i : Nat) (b : i ≤ n) :
    read (value (front D) x D (menu j far policy) plan r) (51*D+4) ((D-n)*(D+1)+i) =
      raw x (menu j far policy) n r 0 i := by
  have e : (front D).bits = (32+extra j)*D+4 := by simp [front,extra,hj]
  have a := selected hs (g := front D) (by simp [Positive,front]) (by simp [size,front])
    e lo hi (early_safe hs hj) hr ok hn 0 i (Nat.zero_le _) b (by simp [front,axis])
    (by simp [front,axis]; omega) (Nat.le_refl _) (Nat.le_refl _)
  simpa [location,axis,size,front] using a

def upper (D t : Nat) := decide (D/2 < t)

theorem side (t : Nat) (ht : t ≤ n) (hn : n ≤ D) :
    axis (upper D t) n t < D/2+1 := by
  by_cases h : D/2 < t <;> simp [upper,axis,h] <;> omega

theorem late (hs : (j,far) ∈ slots) (hj : 8 ≤ j) (lo : 12 ≤ x.pad) (hi : x.pad ≤ 194)
    (hr : r ≤ 512) (hn : n ≤ D) (s i : Nat) (a : s ≤ n) (b : i ≤ n)
    (ok : covered (rear D (upper D s) (upper D i)) x D (menu j far policy) plan r = true) :
    let q := rear D (upper D s) (upper D i)
    read (value q x D (menu j far policy) plan r) q.bits (location q D n s i) =
      raw x (menu j far policy) n r s i := by
  let q := rear D (upper D s) (upper D i)
  have h : D/2+1 < D/2+2 := Nat.lt_succ_self _
  have e : q.bits = (32+extra j)*D+4 := by simp [q,rear,extra,Nat.not_lt.mpr hj]
  have safe : AllSafe q D (menu j far policy) :=
    fun _ _ _ _ => ⟨Or.inl h,Or.inl h⟩
  exact selected hs (g := q) (by simp [Positive,q,rear])
    (Nat.mul_pos (by simp [q,rear]) (by simp [q,rear])) e lo hi safe hr ok hn s i a b
    (side s a hn) (side i b hn) (Nat.le_of_lt h) (Nat.le_of_lt h)

end WarmPass2752
