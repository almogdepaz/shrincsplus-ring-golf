import WarmPacked2752

namespace WarmRep2752
open WarmDemand2752 WarmRaw2752 WarmSheet2752 WarmAxis2752 WarmClip2752 WarmRect2752
open WarmPush2752 WarmPlanes2752 WarmPacked2752 WarmExtent2752
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

def MaskLaw (g : Layout) (trim : Nat → Nat → Nat) : Prop :=
  ∀ (d : Nat) (v : Rows), (∀ n ≤ d, ∀ s i, v n s i < 2^g.bits) →
    trim d (render g v d) = render g (fun n => clip g (v n)) d

def Rep (g : Layout) (d w : Nat) (u : Rows) : Prop :=
  ∃ v : Rows, w = render g v d ∧ ∀ n ≤ d,
    clip g (v n) = localRow g n (u n) ∧ Below (v n) (turn g n (u n))

def Inc (x : Mode) (f : Level) (u : Rows) : Rows
  | 0 => zero
  | n+1 => push x f n (u n)

def Small (g : Layout) (d : Nat) (u : Rows) :=
  ∀ n ≤ d, ∀ s i, u n s i < 2^g.bits

variable {g : Layout} {d w z : Nat} {u v : Rows}

theorem change_rows (h : Rep g d w u) (e : ∀ n ≤ d, u n = v n) : Rep g d w v := by
  obtain ⟨a,eq,ok⟩ := h
  exact ⟨a,eq,fun n hn => by rw [← e n hn]; exact ok n hn⟩

theorem empty : Rep g d 0 (fun _ => zero) := by
  refine ⟨fun _ => zero, ?_, ?_⟩
  · symm
    apply zero_pack
    intro n _
    rw [rect_eq]
    unfold flat zero
    exact blank _ _
  · intro n _
    have z : turn g n zero = zero := by funext s i; simp [turn,orient,zero]
    rw [localRow, z]
    exact ⟨rfl,fun _ _ => Nat.le_refl _⟩

theorem sliced_rep (g : Layout) (d : Nat) (u : Rows) :
    Rep g d (render g (sliced g u) d) u := by
  refine ⟨sliced g u, rfl, ?_⟩
  intro n _
  constructor
  · funext s i
    by_cases h : s < g.keepS ∧ i < g.keepH <;> simp [sliced,localRow,clip,h]
  · intro s i
    unfold sliced localRow clip
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem plus (a : Rep g d w u) (b : Rep g d z v) :
    Rep g d (w+z) (fun n => add (u n) (v n)) := by
  obtain ⟨p,rfl,hp⟩ := a
  obtain ⟨q,rfl,hq⟩ := b
  refine ⟨fun n => add (p n) (q n),?_,?_⟩
  · unfold render
    clear hp hq
    induction d with
    | zero => exact (rect_add _ _ _).symm
    | succ d ih =>
      simp only [pack,rect_add] at ih ⊢
      rw [← ih, Nat.mul_add]
      ac_rfl
  · intro n hn
    obtain ⟨ap,bp⟩ := hp n hn
    obtain ⟨aq,bq⟩ := hq n hn
    rw [clip_add,ap,aq,localRow,localRow,localRow,turn_add,clip_add]
    exact ⟨rfl,mono_add bp bq⟩

theorem times (k : Nat) (a : Rep g d w u) :
    Rep g d (w*k) (fun n => scale k (u n)) := by
  obtain ⟨p,rfl,hp⟩ := a
  refine ⟨fun n => scale k (p n),?_,?_⟩
  · unfold render
    clear hp
    induction d with
    | zero => rw [pack, pack, rect_scale, Nat.mul_comm]
    | succ d ih =>
      simp only [pack,rect_scale] at ih ⊢
      rw [← ih,Nat.add_mul]
      ac_rfl
  · intro n hn
    obtain ⟨ap,bp⟩ := hp n hn
    rw [clip_scale,ap,localRow,localRow,turn_scale,clip_scale]
    exact ⟨rfl,mono_scale _ bp⟩

theorem lifted {x : Mode} {f : Level} (hg : Positive g) (hx : 12 ≤ x.pad)
    (safe : ∀ n ≤ d, Safe g f n) (fit : Small g d u)
    (ext : ∀ n ≤ d, Fits false n (u n)) :
    Rep g (d+1) (packedPush g x f d (render g (sliced g u) d)) (Inc x f u) := by
  refine ⟨raised g x f u, pack_push g x f u d hg hx safe fit, ?_⟩
  intro n hn
  cases n with
  | zero =>
    have z : turn g 0 zero = zero := by funext s i; simp [turn,orient,zero]
    rw [raised,Inc,localRow,z]
    exact ⟨rfl,fun _ _ => Nat.le_refl _⟩
  | succ n =>
    have h := ext n (by omega)
    exact ⟨pushed _ _ _ h,before_mask _ _ _ h⟩

theorem finish {trim : Nat → Nat → Nat} (law : MaskLaw g trim)
    (a : Rep g d w u) (fit : Small g d u) : trim d w = render g (sliced g u) d := by
  obtain ⟨p,rfl,hp⟩ := a
  have t : ∀ n ≤ d, ∀ s i, p n s i < 2^g.bits := by
    intro n hn s i
    apply Nat.lt_of_le_of_lt ((hp n hn).2 s i)
    unfold turn orient
    have z : 0 < (2:Nat)^g.bits := Nat.pow_pos (by decide)
    (repeat' split) <;> first | exact z | exact fit n hn _ _
  rw [law d p t]
  apply pack_eq
  intro n hn
  dsimp only
  rw [(hp n hn).1]
  rfl

end WarmRep2752
