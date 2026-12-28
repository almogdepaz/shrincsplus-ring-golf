import WarmPush2752

namespace WarmPacked2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmAxis2752 WarmClip2752 WarmRect2752
open WarmPush2752 WarmPlanes2752
open WarmTotal2752 (padding)
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Rows := Nat → Row

def render (g : Layout) (u : Rows) (d : Nat) :=
  pack (plane g) (fun n => rect g (u n)) d

def sliced (g : Layout) (u : Rows) : Rows := fun n => localRow g n (u n)

def raised (g : Layout) (x : Mode) (f : Level) (u : Rows) : Rows
  | 0 => zero
  | n+1 => stencil g x f n (localRow g n (u n))

theorem pack_eq (p d : Nat) {a b : Nat → Nat} (h : ∀ n ≤ d, a n = b n) :
    pack p a d = pack p b d := by
  induction d with
  | zero => exact h 0 (Nat.le_refl _)
  | succ d ih => rw [pack, pack, h _ (Nat.le_refl _), ih (fun n hn => h n (by omega))]

theorem render_slice (g : Layout) (u : Rows) (d : Nat) (hg : Positive g) :
    render g (sliced g u) d = pack (plane g) (fun n => sheet g n (u n)) d :=
  pack_eq _ _ (fun _ _ => rect_sheet hg _ _)

theorem pack_raise (p d : Nat) (a : Nat → Nat) (hz : a 0 = 0) :
    pack p a (d+1) = pack p (fun n => a (n+1)) d := by
  induction d with
  | zero => simp [pack,hz]
  | succ d ih => rw [pack, ih, pack]

theorem weighted (p d : Nat) (a : Nat → Nat) (k l : Nat) (hl : l ≤ k) :
    pack p (fun n => (if n = 0 then l else k)*a n) d +
      ((k-l)*a 0)*2^(p*d) = k*pack p a d := by
  induction d with
  | zero =>
    simp only [pack, if_true, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    rw [← Nat.add_mul, Nat.add_sub_of_le hl]
  | succ d ih =>
    rw [pack, if_neg (by omega : d+1 ≠ 0), pack, Nat.mul_succ p d, Nat.pow_add,
      Nat.mul_add k, Nat.mul_left_comm k (2^p), ← ih, Nat.mul_add (2^p)]
    ac_rfl

def bill (g : Layout) (f : Level) (p w : Nat) :=
  let u := max f.a (p*f.b)
  let v := max f.c (p*f.e)
  let l := if g.flipH then (w*f.b) + ((w*u) <<< g.bits)
           else (w*u) + ((w*f.b) <<< g.bits)
  let h := if g.flipH then (w*f.e) + ((w*v) <<< g.bits)
           else (w*v) + ((w*f.e) <<< g.bits)
  if g.flipS then h + (l <<< line g) else l + (h <<< line g)

theorem bill_eq (g : Layout) (f : Level) (p w : Nat) :
    bill g f p w = mix g f p*w := by
  cases hs : g.flipS <;> cases hi : g.flipH <;>
    simp [bill, mix, cell, factor, hs, hi, Nat.shiftLeft_eq, Nat.add_mul] <;> ac_rfl

def directPush (g : Layout) (x : Mode) (f : Level) (d w : Nat) :=
  if w = 0 then 0 else
  let k := bill g f x.pad w
  if x.fresh then
    let t := plane g*d
    let z := w >>> t
    k - ((bill g f x.pad z - bill g f 12 z) <<< t)
  else k

def pair (flip : Bool) (s a b : Nat) :=
  if flip then b + (a <<< s) else a + (b <<< s)

def fixRow (w t a u : Nat) :=
  w*a - (((w >>> t)*(a-u)) <<< t)

def packedPush (g : Layout) (x : Mode) (f : Level) (d w : Nat) :=
  if w = 0 then 0 else
  let row := pair g.flipH g.bits
  let a := row (max f.a (x.pad*f.b)) f.b
  let c := row (max f.c (x.pad*f.e)) f.e
  let u := if x.fresh then row (max f.a (12*f.b)) f.b else a
  let v := if x.fresh then row (max f.c (12*f.e)) f.e else c
  let lo := fixRow w (plane g*d) a u
  let hi := if c = 4*a ∧ v = 4*u then lo <<< 2 else fixRow w (plane g*d) c v
  pair g.flipS (line g) lo hi

theorem fix_eq (w t a u : Nat) (hu : u ≤ a) :
    fixRow w t a u = (w - ((w >>> t) <<< t))*a + ((w >>> t) <<< t)*u := by
  have z : (w >>> t) <<< t ≤ w := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  let k := (w >>> t) <<< t
  have h : k*u ≤ k*a := Nat.mul_le_mul_left _ hu
  have h' : k*a ≤ w*a := Nat.mul_le_mul_right _ z
  have e : ((w >>> t)*(a-u)) <<< t = k*(a-u) := by
    simp only [k,Nat.shiftLeft_eq]; ac_rfl
  rw [fixRow,e,Nat.mul_sub,Nat.sub_mul]
  change w*a - (k*a-k*u) = w*a-k*a+k*u
  omega

theorem fix_scale (w t a u : Nat) (hu : u ≤ a) :
    fixRow w t (4*a) (4*u) = fixRow w t a u <<< 2 := by
  rw [fix_eq _ _ _ _ (Nat.mul_le_mul_left 4 hu),fix_eq _ _ _ _ hu,
    Nat.shiftLeft_eq _ 2,show (2:Nat)^2 = 4 by decide,Nat.add_mul]
  ac_rfl

theorem pair_le (b : Bool) (s : Nat) {a c u v : Nat} (ha : u ≤ a) (hc : v ≤ c) :
    pair b s u v ≤ pair b s a c := by
  cases b <;> simp only [pair,Nat.shiftLeft_eq,Bool.false_eq_true,if_false,if_true]
  · exact Nat.add_le_add ha (Nat.mul_le_mul_right _ hc)
  · exact Nat.add_le_add hc (Nat.mul_le_mul_right _ ha)

theorem fix_pair (w t : Nat) (b : Bool) (s a c u v : Nat) (ha : u ≤ a) (hc : v ≤ c) :
    pair b s (fixRow w t a u) (fixRow w t c v) =
      fixRow w t (pair b s a c) (pair b s u v) := by
  rw [fix_eq _ _ _ _ ha,fix_eq _ _ _ _ hc,fix_eq _ _ _ _ (pair_le b s ha hc)]
  cases b <;> simp only [pair,Nat.shiftLeft_eq,Bool.false_eq_true,if_false,if_true,
    Nat.mul_add,Nat.add_mul] <;> ac_rfl

def horizontal (g : Layout) (p a b : Nat) :=
  pair g.flipH g.bits (max a (p*b)) b

theorem horizontal_le (g : Layout) {p q : Nat} (hp : p ≤ q) (a b : Nat) :
    horizontal g p a b ≤ horizontal g q a b :=
  pair_le _ _ (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.le_max_right _ _)⟩) (Nat.le_refl _)

theorem pair_mix (g : Layout) (f : Level) (p : Nat) :
    pair g.flipS (line g) (horizontal g p f.a f.b) (horizontal g p f.c f.e) =
      mix g f p := by
  cases hs : g.flipS <;> cases hi : g.flipH <;>
    simp [horizontal,pair,mix,cell,factor,hs,hi,Nat.shiftLeft_eq,Nat.add_mul] <;> ac_rfl

theorem fix_both (w t : Nat) (b : Bool) (s a c u v : Nat) (ha : u ≤ a) (hc : v ≤ c) :
    pair b s (fixRow w t a u)
      (if c = 4*a ∧ v = 4*u then fixRow w t a u <<< 2 else fixRow w t c v) =
      fixRow w t (pair b s a c) (pair b s u v) := by
  rw [← fix_pair w t b s a c u v ha hc]
  split
  next e => rw [e.1,e.2,fix_scale w t a u ha]
  rfl

theorem packed_eq (g : Layout) (x : Mode) (f : Level) (d w : Nat) (hx : 12 ≤ x.pad) :
    packedPush g x f d w = directPush g x f d w := by
  unfold packedPush directPush
  by_cases h : w = 0
  · simp [h]
  cases hf : x.fresh
  · simp only [if_neg h,Bool.false_eq_true,if_false]
    rw [fix_both _ _ _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)]
    change fixRow _ _ (pair _ _ (horizontal g x.pad f.a f.b) (horizontal g x.pad f.c f.e))
      (pair _ _ (horizontal g x.pad f.a f.b) (horizontal g x.pad f.c f.e)) = _
    rw [pair_mix,bill_eq]
    simp [fixRow,Nat.mul_comm]
  · simp only [if_neg h,if_true]
    erw [fix_both _ _ _ _ _ _ _ _ (horizontal_le g hx f.a f.b) (horizontal_le g hx f.c f.e)]
    change fixRow _ _ (pair _ _ (horizontal g x.pad f.a f.b) (horizontal g x.pad f.c f.e))
      (pair _ _ (horizontal g 12 f.a f.b) (horizontal g 12 f.c f.e)) = _
    rw [pair_mix,pair_mix,bill_eq,bill_eq,bill_eq,← Nat.sub_mul,fixRow,
      Nat.mul_comm w, Nat.mul_comm (w >>> _)]

theorem packed_zero (g : Layout) (x : Mode) (f : Level) (d : Nat) :
    packedPush g x f d 0 = 0 := by simp [packedPush]

theorem correction (g : Layout) (x : Mode) (f : Level) (d : Nat) (a : Nat → Nat)
    (hx : 12 ≤ x.pad) (fit : ∀ n ≤ d, a n < 2^plane g) :
    packedPush g x f d (pack (plane g) a d) =
      pack (plane g) (fun n => mix g f (padding x n)*a n) d := by
  have z := drop (plane g) a d 0 (Nat.zero_le _) fit
  rw [Nat.sub_zero, pack] at z
  let l := mix g f (padding x 0)
  let k := mix g f x.pad
  have le : l ≤ k := mix_mono g f (by unfold padding; split <;> omega)
  have e : (fun n => mix g f (padding x n)*a n) =
      fun n => (if n = 0 then l else k)*a n := by
    funext n
    by_cases hn : n = 0 <;> simp [hn,k,l,padding]
  rw [e]
  have h := weighted (plane g) d a k l le
  rw [packed_eq g x f d _ hx]
  unfold directPush
  split
  next hw => rw [hw,Nat.mul_zero] at h; omega
  dsimp only
  rw [bill_eq]
  cases hf : x.fresh
  · have hl : l = k := by simp [l,k,padding,hf]
    rw [if_neg (by decide : false ≠ true)]
    simp only [hl, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h ⊢
    exact h.symm
  · have hl : l = mix g f 12 := by simp [l,padding,hf]
    rw [if_pos rfl, z, bill_eq, bill_eq, ← Nat.sub_mul, Nat.shiftLeft_eq, ← hl]
    change k * pack _ _ _ - ((k-l)*a 0)*2^(plane g*d) = _
    omega

theorem pack_push (g : Layout) (x : Mode) (f : Level) (u : Rows) (d : Nat)
    (hg : Positive g) (hx : 12 ≤ x.pad) (safe : ∀ n ≤ d, Safe g f n)
    (fit : ∀ n ≤ d, ∀ s i, u n s i < 2^g.bits) :
    packedPush g x f d (render g (sliced g u) d) = render g (raised g x f u) (d+1) := by
  rw [render_slice g u d hg, correction g x f d _ hx
    (fun n hn => sheet_fits g n _ (fit n hn)), render, pack_raise]
  · apply pack_eq
    intro n hn
    exact (mix_eq g x f n (u n) (safe n hn) hg).symm
  · simp only [raised,rect_eq]
    unfold flat zero
    exact blank _ _

end WarmPacked2752
