import Uniform2754IncompleteAreaFee
/-!
Blocks of starts for the area sides (docs/reduction/AreaBlocks2752.md, §3).

`layerSlots` writes one layer of `areaUnits` as a sum over its slots `a ∈ [0, N]`, each slot
counted by `residueCount` and weighted `E` at the two ends and `I` inside.  `slotsShift` moves
those slots by `δ ≥ 0` into a longer area `[0, N']` with `N + δ ≤ N'`: an inner slot stays inner and
an end slot pays at least `E`, so with `E ≤ I` the sum can only grow.  `areaBlock` then states
`areaUnits L h y u I E ≤ areaUnits L' h y0 u I E` whenever `y0 ≤ y` and `y + L ≤ y0 + L'`: the
units of every start of a block `[y0, y0+D)` are at most those of the area of length `L+D-1` at
`y0`, so one fee serves the whole block.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout
namespace Backward

/-- The weight of slot `a` in an area of `N+1` slots: `E` at the two ends, `I` inside. -/
def slotWeight (N a : ℤ) (Ii Ei : ℕ) : ℕ := if a = 0 ∨ a = N then Ei else Ii

theorem layerSlots (n : ℕ) (s N : ℤ) (Ii Ei : ℕ) (pos : 0 < N) (small : N+1 ≤ 2049) :
    (layerMass n s N - (residueCount n (0-s) + residueCount n (N-s))) * Ii +
      (residueCount n (0-s) + residueCount n (N-s)) * Ei =
    ∑ a ∈ Icc 0 N, residueCount n (a-s) * slotWeight N a Ii Ei := by
  set c := fun a : ℤ => residueCount n (a-s)
  have sub : ({0,N} : Finset ℤ) ⊆ Icc 0 N := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rw [mem_Icc]
    omega
  have ne : (0:ℤ) ≠ N := ne_of_lt pos
  have mass := massCount n s N small
  have split := sum_sdiff (f := c) sub
  rw [sum_pair ne] at split
  have wsplit := sum_sdiff (f := fun a => c a * slotWeight N a Ii Ei) sub
  rw [sum_pair ne] at wsplit
  have inner : ∑ a ∈ Icc 0 N \ {0,N}, c a * slotWeight N a Ii Ei =
      (∑ a ∈ Icc 0 N \ {0,N}, c a) * Ii := by
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_sdiff,mem_insert,mem_singleton] at ha
    simp only [slotWeight]
    rw [if_neg ha.2]
  have w0 : slotWeight N 0 Ii Ei = Ei := by simp [slotWeight]
  have wN : slotWeight N N Ii Ei = Ei := by simp [slotWeight]
  rw [←wsplit,inner,w0,wN,←mass,←split]
  show (∑ a ∈ Icc 0 N \ {0,N}, c a + (c 0 + c N) - (c 0 + c N)) * Ii + (c 0 + c N) * Ei =
    (∑ a ∈ Icc 0 N \ {0,N}, c a) * Ii + (c 0 * Ei + c N * Ei)
  rw [Nat.add_sub_cancel,add_mul]

theorem slotsShift (n : ℕ) (s N N' δ : ℤ) (Ii Ei : ℕ) (hEI : Ei ≤ Ii) (hδ : 0 ≤ δ)
    (hN : N + δ ≤ N') :
    ∑ a ∈ Icc 0 N, residueCount n (a-s) * slotWeight N a Ii Ei ≤
      ∑ a ∈ Icc 0 N', residueCount n (a-(s+δ)) * slotWeight N' a Ii Ei := by
  set g := fun b : ℤ => residueCount n (b-(s+δ)) * slotWeight N' b Ii Ei
  have point : ∀ a ∈ Icc 0 N, residueCount n (a-s) * slotWeight N a Ii Ei ≤ g (a+δ) := by
    intro a ha
    rw [mem_Icc] at ha
    have eq : a+δ-(s+δ) = a-s := by ring
    simp only [g,eq]
    apply Nat.mul_le_mul_left
    simp only [slotWeight]
    by_cases hb : a+δ = 0 ∨ a+δ = N'
    · have ha' : a = 0 ∨ a = N := by omega
      rw [if_pos hb,if_pos ha']
    · rw [if_neg hb]
      split_ifs <;> omega
  have img : (Icc 0 N).image (· + δ) ⊆ Icc 0 N' := by
    intro b hb
    rw [mem_image] at hb
    obtain ⟨a,ha,rfl⟩ := hb
    rw [mem_Icc] at ha ⊢
    omega
  calc ∑ a ∈ Icc 0 N, residueCount n (a-s) * slotWeight N a Ii Ei
      ≤ ∑ a ∈ Icc 0 N, g (a+δ) := sum_le_sum point
    _ = ∑ b ∈ (Icc 0 N).image (· + δ), g b :=
        (sum_image (fun a _ b _ h => add_right_cancel h)).symm
    _ ≤ ∑ b ∈ Icc 0 N', g b := sum_le_sum_of_subset img

theorem layerBlock (L L' : ℕ) (y y0 : ℤ) (u : Spot) (i Ii Ei : ℕ) (hEI : Ei ≤ Ii)
    (pos : 0 < L) (lo : y0 ≤ y) (hi : y + L ≤ y0 + L') (small : (L':ℤ)*size i+1 ≤ 2049) :
    (layerMass (11+i-u.1) (intervalStart y u i) ((L:ℤ)*size i) - endCount L y u i) * Ii +
        endCount L y u i * Ei ≤
      (layerMass (11+i-u.1) (intervalStart y0 u i) ((L':ℤ)*size i) - endCount L' y0 u i) * Ii +
        endCount L' y0 u i * Ei := by
  have sp := size_pos i
  have hL : (L:ℤ) ≤ L' := by omega
  have pos' : 0 < L' := by omega
  have hN : 0 < (L:ℤ)*size i := mul_pos (by exact_mod_cast pos) sp
  have hN' : 0 < (L':ℤ)*size i := mul_pos (by exact_mod_cast pos') sp
  have smallL : (L:ℤ)*size i+1 ≤ 2049 := by nlinarith
  unfold endCount
  rw [layerSlots _ _ _ _ _ hN smallL,layerSlots _ _ _ _ _ hN' small]
  have st : intervalStart y0 u i = intervalStart y u i + size i*(y-y0) := by
    unfold intervalStart
    ring
  rw [st]
  apply slotsShift _ _ _ _ _ _ _ hEI
  · exact mul_nonneg (le_of_lt sp) (by omega)
  · nlinarith

/-- **Block lemma.** For `y0 ≤ y` and `y + L ≤ y0 + L'`, and edge coefficients at most the
interior ones, the area units at start `y` and length `L` are at most those at start `y0` and
length `L'`. -/
theorem areaBlock (L L' h : ℕ) (y y0 : ℤ) (u : Spot) (I E : ℕ → ℕ → ℕ)
    (hEI : ∀ i < h, E u.1 i ≤ I u.1 i) (pos : 0 < L) (lo : y0 ≤ y) (hi : y + L ≤ y0 + L')
    (small : ∀ i < h, (L':ℤ)*size i+1 ≤ 2049) :
    areaUnits L h y u I E ≤ areaUnits L' h y0 u I E := by
  unfold areaUnits
  refine sum_le_sum fun i hi' => ?_
  rw [mem_range] at hi'
  exact layerBlock L L' y y0 u i _ _ (hEI i hi') pos lo hi (small i hi')

end Backward
end Stem.Layout
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
