import WarmRectangle2752
import WarmLanesDot2752

namespace WarmLaneBridge2752
open Finset WarmFee2752 WarmDigits2752
open WarmRectangle2752 (Plane piece Part)
set_option Elab.async false

def weights : Weights := ⟨Nat.choose,Nat.descFactorial,Nat.factorial⟩

theorem as_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem as_lane (A B : Plane) (p y : ℕ) :
    WarmRectangle2752.lane weights A B p y = WarmLanes2752.lane A B p y := by
  rw [WarmLanes2752.lane_fee]
  simp only [WarmRectangle2752.lane,weights,as_sum,WarmFactor2752.fee]

def scalar (U V d shift : ℕ) :=
  digit (cut U 640 (d+1) * cut V 640 (d+1)) 640 d * 2^shift

/-- One fixed rectangle with the finished dual in reverse order. -/
theorem scalar_eq (U V d shift : ℕ) (A B : ℕ → Plane) (p y G : ℕ → ℕ)
    (hd : d+1 ≤ 1653000) (hp : ∀ i ≤ d, p i ≤ 28)
    (ha : ∀ i ≤ d, ∀ a h, A i a h ≤ 2^170)
    (hb : ∀ i ≤ d, ∀ t j, B i t j ≤ 2^170)
    (hg : ∀ i ≤ d, G i ≤ 2^170)
    (hu : ∀ i ≤ d, digit U 640 i = WarmRectangle2752.lane weights (A i) (B i) (p i) (y i))
    (hv : ∀ i ≤ d, digit V 640 (d-i) = G i) :
    scalar U V d shift =
      total (fun i => WarmRectangle2752.lane weights (A i) (B i) (p i) (y i) * G i)
        (d+1) * 2^shift := by
  unfold scalar
  rw [← poly_eval,← poly_eval V, WarmLanes2752.dot_lanes d shift _ _ hd,as_sum]
  · apply congrArg (fun z : ℕ => z * 2^shift)
    apply sum_congr rfl
    intro i hi
    have h : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [poly_coeff,poly_coeff,if_pos (show i < d+1 by omega),
      if_pos (show d-i < d+1 by omega),hu i h,hv i h]
  · intro i hi
    refine ⟨A i,B i,p i,y i,hp i hi,ha i hi,hb i hi,?_⟩
    rw [poly_coeff,if_pos (show i < d+1 by omega),hu i hi,as_lane]
  · intro i hi
    have e := hv (d-i) (by omega)
    rw [show d-(d-i) = i by omega] at e
    rw [poly_coeff,if_pos (show i < d+1 by omega),e]
    exact hg _ (by omega)

end WarmLaneBridge2752
