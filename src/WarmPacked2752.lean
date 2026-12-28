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

def packedPush (g : Layout) (x : Mode) (f : Level) (d w : Nat) :=
  if w = 0 then 0 else
  let k := bill g f x.pad w
  if x.fresh then
    let t := plane g*d
    let z := w >>> t
    k - ((bill g f x.pad z - bill g f 12 z) <<< t)
  else k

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
  unfold packedPush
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
