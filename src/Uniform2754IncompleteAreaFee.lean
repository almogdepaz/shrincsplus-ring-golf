import Uniform2754IncompleteSidePricing
import Uniform2754IncompleteAreaWidth
import Uniform2754IncompletePrefixWeightedArea
/-!
An integer fee for the area sides.

`areaFee` is the area analogue of `SideEval.fee`.  At the endpoint `b` it reads the tile
`(j, x) = decode b` and charges the basic price times one plus the area bonus, with the bonus
written through the exact layer counts: at level `i < h` the follow mass of the layer is
`layerMass`, its two end slots carry `c = residueCount` at `0` and at `L·2^i`, and the interior
`layerMass - c` pays the interior coefficient `I j i` while the ends pay the edge coefficient
`E j i`, both over the common denominator `Q`.  `areaPrices` proves `Prices` for the area rate
`unitFee m p (spotBonus exactFollow v R r p x y)` whenever the coefficients bound the layer fees,
`layerFee .. i 2 / 2^(11+i-j) ≤ I j i / Q` and `layerFee .. i 1 / 2^(11+i-j) ≤ E j i / Q`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.SideEval

/-- The two end counts of layer `i` for the source `u` at start `y`. -/
def endCount (L : ℕ) (y : ℤ) (u : Spot) (i : ℕ) : ℕ :=
  residueCount (11+i-u.1) (0-intervalStart y u i) +
    residueCount (11+i-u.1) ((L:ℤ)*size i-intervalStart y u i)

/-- The bonus numerator over `Q`, less `Q`. -/
def areaUnits (L h : ℕ) (y : ℤ) (u : Spot) (I E : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range h,
    ((layerMass (11+i-u.1) (intervalStart y u i) ((L:ℤ)*size i) - endCount L y u i) * I u.1 i +
      endCount L y u i * E u.1 i)

/-- The integer area fee at endpoint `b` for the incoming value `value`. -/
def areaFee (m L h p Q : ℕ) (I E : ℕ → ℕ → ℕ) (y : ℕ) (b value : ℕ) : ℕ :=
  let d := _root_.Uniform2754.SideEval.decode b
  let a := _root_.Uniform2754.SideEval.base d.1 d.2 p
  if m ≤ d.1 then
    (a.1 * (Q + areaUnits L h y (d.1,(d.2:ℤ)) I E) * value + a.2*Q - 1) / (a.2*Q)
  else 0

private theorem roundUp (n d : ℕ) (pos : 0 < d) : n ≤ d*((n+d-1)/d) := by
  have eq := Nat.mod_add_div (n+d-1) d
  have lt := Nat.mod_lt (n+d-1) pos
  omega

theorem endsLe (L : ℕ) (y : ℤ) (u : Spot) (i : ℕ) (pos : 0 < L)
    (small : (L:ℤ)*size i+1 ≤ 2049) :
    endCount L y u i ≤ layerMass (11+i-u.1) (intervalStart y u i) ((L:ℤ)*size i) := by
  have hN : 0 < (L:ℤ)*size i := mul_pos (by exact_mod_cast pos) (size_pos i)
  have eq := massCount (11+i-u.1) (intervalStart y u i) ((L:ℤ)*size i) small
  rw [←eq,endCount]
  have sub : ({0,(L:ℤ)*size i} : Finset ℤ) ⊆ Icc 0 ((L:ℤ)*size i) := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rw [mem_Icc]
    omega
  have pair := sum_le_sum_of_subset (f := fun a => residueCount (11+i-u.1) (a-intervalStart y u i)) sub
  rw [sum_pair (ne_of_lt hN)] at pair
  exact pair

theorem layerBound {h : ℕ} (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ) (y : ℤ) (u : Spot)
    (i : ℕ) (age : u.1 < 11) (pos : 0 < L) (small : (L:ℤ)*size i+1 ≤ 2049)
    {Q : ℕ} (hQ : 0 < Q) {I E : ℕ}
    (hI : layerFee (L:=L) v R r p x i 2 / 2^(11+i-u.1) ≤ (I:ℚ)/Q)
    (hE : layerFee (L:=L) v R r p x i 1 / 2^(11+i-u.1) ≤ (E:ℚ)/Q) :
    bonusLayer (L:=L) v R r p x y u i ≤
      (((layerMass (11+i-u.1) (intervalStart y u i) ((L:ℤ)*size i) - endCount L y u i) * I +
        endCount L y u i * E : ℕ) : ℚ) / Q := by
  have le := endsLe L y u i pos small
  set M := layerMass (11+i-u.1) (intervalStart y u i) ((L:ℤ)*size i)
  set c := endCount L y u i
  set n := 11+i-u.1
  have hc : (c:ℚ) = (residueCount n (0-intervalStart y u i) : ℚ) +
      (residueCount n ((L:ℤ)*size i-intervalStart y u i) : ℚ) := by
    simp only [c,endCount,n,Nat.cast_add]
  have e0 := intervalRate y u i 0 age
  have eN := intervalRate y u i ((L:ℤ)*size i) age
  have form : bonusLayer (L:=L) v R r p x y u i =
      ((M - c : ℕ) : ℚ) * (layerFee (L:=L) v R r p x i 2 / 2^n) +
        (c:ℚ) * (layerFee (L:=L) v R r p x i 1 / 2^n) := by
    unfold bonusLayer
    dsimp only
    rw [e0,eN,Nat.cast_sub le,hc]
    field_simp
    ring
  rw [form]
  have hd : (0:ℚ) < Q := by exact_mod_cast hQ
  have b1 := mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg (M-c))
  have b2 := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg c)
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  push_cast
  field_simp

theorem areaPrices (m L : ℕ) (v : Tilt q t (Secondary.height t L) L) (R : Roots)
    (r P Q : ℕ) (x : ℚ) (I E : ℕ → ℕ → ℕ) (y : ℕ)
    (pos : 0 < L) (hQ : 0 < Q) (small : y < 2048)
    (hI : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 2 / 2^(11+i-j) ≤ (I j i : ℚ)/Q)
    (hE : ∀ j < 11, ∀ i < Secondary.height t L,
      layerFee (L:=L) v R r ((P:ℚ)/1000) x i 1 / 2^(11+i-j) ≤ (E j i : ℚ)/Q) :
    Prices (unitFee m ((P:ℚ)/1000) (spotBonus (L:=L) exactFollow v R r ((P:ℚ)/1000) x y))
      (areaFee m L (Secondary.height t L) P Q I E y) y := by
  intro z mem endLe val
  obtain ⟨age,lo,hi⟩ := (slotsMem z).mp mem
  have id := (indexTile z mem (by omega)).1
  have zeq : ((z.1,((z.2.toNat:ℕ):ℤ)) : Spot) = z := by
    ext
    · rfl
    · exact Int.toNat_of_nonneg lo
  have hd : (0:ℚ) < Q := by exact_mod_cast hQ
  unfold unitFee areaFee
  simp only [id,zeq]
  split
  · rename_i hm
    obtain ⟨apos,beq⟩ := basePrice P z mem
    set a := _root_.Uniform2754.SideEval.base z.1 z.2.toNat P
    rw [beq,areaAtHeight v R r _ x y z age pos]
    set U := areaUnits L (Secondary.height t L) y z I E
    have bon : 1 + ∑ i ∈ range (Secondary.height t L), bonusLayer (L:=L) v R r ((P:ℚ)/1000) x y z i ≤
        ((Q + U : ℕ) : ℚ) / Q := by
      have each := sum_le_sum fun i (hi : i ∈ range (Secondary.height t L)) =>
        layerBound v R r ((P:ℚ)/1000) x y z i age pos
          ((smallLayer t L i (mem_range.mp hi)).trans (by decide)) hQ
          (hI z.1 age i (mem_range.mp hi)) (hE z.1 age i (mem_range.mp hi))
      rw [←sum_div] at each
      have split : ((Q + U : ℕ) : ℚ) / Q = 1 + (U:ℚ)/Q := by
        rw [Nat.cast_add,add_div,div_self hd.ne']
      rw [split]
      refine add_le_add le_rfl (each.trans (le_of_eq ?_))
      simp only [U,areaUnits,Nat.cast_sum]
    have ha2 : (0:ℚ) < a.2 := by exact_mod_cast apos
    have nnb : (0:ℚ) ≤ (a.1:ℚ)/a.2 := by positivity
    have step1 : (a.1:ℚ)/a.2 * (1 + ∑ i ∈ range (Secondary.height t L),
        bonusLayer (L:=L) v R r ((P:ℚ)/1000) x y z i) * val ≤
        (a.1:ℚ)/a.2 * (((Q + U : ℕ) : ℚ) / Q) * val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bon nnb) (Nat.cast_nonneg _)
    refine step1.trans ?_
    have den : 0 < a.2*Q := Nat.mul_pos apos hQ
    have ru := roundUp (a.1*(Q+U)*val) (a.2*Q) den
    have ru' : ((a.1*(Q+U)*val : ℕ) : ℚ) ≤ ((a.2*Q : ℕ) : ℚ) *
        (((a.1*(Q+U)*val + a.2*Q - 1)/(a.2*Q) : ℕ) : ℚ) := by
      exact_mod_cast ru
    have eq : (a.1:ℚ)/a.2 * (((Q + U : ℕ) : ℚ) / Q) * val =
        ((a.1*(Q+U)*val : ℕ) : ℚ) / ((a.2*Q : ℕ) : ℚ) := by
      push_cast
      field_simp
    rw [eq,div_le_iff₀ (by positivity : (0:ℚ) < ((a.2*Q:ℕ):ℚ))]
    linarith
  · rw [zero_mul]
    exact Nat.cast_nonneg _

#print axioms endsLe
#print axioms layerBound
#print axioms areaPrices
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
