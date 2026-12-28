import WarmFee2752

namespace WarmRegion2752
open WarmFee2752 WarmSource2752
open WarmBanks2752 (Book)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def select (x : Input) (f : Rate) : Rate :=
  fun u => if u.big then f {x with big := true} else f {x with big := false}

def price (w : Weights) (books : Bool → Book) (x : Input) :=
  fee w (select x (front books)) (select x (rear books)) x

theorem select_eq (x : Input) (f : Rate) (a e : Nat) :
    select x f (mode x a e) = f (mode x a e) := by
  cases h : flag a e <;> simp [select,mode,h]

theorem price_eq (w : Weights) {books : Bool → Book} {x : Input} {c : Cell}
    (hq : x.q ≤ 28) (hp : c.s+c.p ≤ x.q) (ok : check books x c = true) (y : Nat) :
    price w books x c y = fee w rawFront rawRear x c y := by
  rw [← fee_eq w hq hp ok]
  unfold price fee
  congr 2
  apply total_eq
  intro r _
  apply total_eq
  intro a _
  apply total_eq
  intro h _
  simp only [one,select_eq]

end WarmRegion2752
