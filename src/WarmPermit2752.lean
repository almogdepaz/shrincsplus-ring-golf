import WarmRegion2752

namespace WarmPermit2752
open WarmFee2752 WarmSource2752 WarmPool2752
open WarmBanks2752 (Book)
set_option Elab.async false
set_option maxHeartbeats 1800000

def individualFront : Rate := fun x c a h =>
  raised x a (left x (c.m%16) c.k a 0 h)

def individualRear : Rate := fun x c e i =>
  raised x e (right x (c.v%16) (limit x.q (c.v%16) (c.j+c.b)) e c.s i)

structure Rows (A B : Rate) (x : Input) (c : Cell) : Prop where
  front : ∀ big a h, c.k+a ≤ x.q → h ≤ a →
    A {x with big} c a h ≤ individualFront {x with big} c a h
  rear : ∀ big e i, e ≤ x.q → c.s ≤ e → i ≤ e →
    B {x with big} c e i ≤ individualRear {x with big} c e i

theorem individual (x : Input) (c : Cell) : Rows individualFront individualRear x c :=
  ⟨fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ _ _ => Nat.le_refl _⟩

theorem total_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem front_bound (x : Input) (c : Cell) (a h : Nat) :
    individualFront x c a h ≤ rawFront x c a h :=
  WarmPool2752.front_le x (Nat.mod_lt c.m (by decide : 0 < 16)) _ _ _

theorem rear_bound (x : Input) (c : Cell) (e i : Nat) :
    individualRear x c e i ≤ rawRear x c e i := by
  apply WarmPool2752.rear_le
  · omega
  · unfold limit
    split <;> omega
  · unfold limit
    split <;> simp_all

variable {x : Input} {c : Cell} {A B : Rate}

theorem one_bound (w : Weights) (rows : Rows A B x c)
    (hs : c.j+c.s ≤ c.k) (hp : c.k+c.p ≤ x.q)
    (y r a h : Nat) (hh : h ≤ a) :
    one w A B x c y r a h ≤ one w rawFront rawRear x c y r a h := by
  simp only [one]
  split
  next g =>
    refine Nat.mul_le_mul (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
    · exact Nat.le_trans (rows.front _ _ _ (by omega) hh) (front_bound _ _ _ _)
    · exact Nat.le_trans (rows.rear _ _ _ (by omega) (by omega) g.2.2.2)
        (rear_bound _ _ _ _)
  next => exact Nat.le_refl _

theorem pooled (w : Weights) (rows : Rows A B x c)
    (hs : c.j+c.s ≤ c.k) (hp : c.k+c.p ≤ x.q) (y : Nat) :
    fee w A B x c y ≤ fee w rawFront rawRear x c y := by
  unfold fee
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply total_mono
  intro r _
  apply total_mono
  intro a _
  apply total_mono
  intro h hh
  exact one_bound w rows hs hp y r a h (by omega)

theorem book_bound (w : Weights) (rows : Rows A B x c)
    (hs : c.j+c.s ≤ c.k) (hp : c.k+c.p ≤ x.q) (hq : x.q ≤ 28)
    {books : Bool → Book} (ok : check books x c = true) (y : Nat) :
    fee w A B x c y ≤ WarmRegion2752.price w books x c y := by
  rw [WarmRegion2752.price_eq w hq (by omega) ok]
  exact pooled w rows hs hp y

end WarmPermit2752
