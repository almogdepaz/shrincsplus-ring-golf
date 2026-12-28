import Uniform2754IncompleteAreaForward
import Uniform2754IncompleteSideBridge
/-!
An integer forward sweep for the side bills (docs/reduction/AreaBlocks2752.md, §5).

A table `F e r` holds the value of the chains that end at position `e` after a last step from `r`.
`fwdIn F g scale r e` is what enters the tile ending at `e` from position `r`: the origin
(`scale` at `r = 0`) and the steps into `r` that started before `start e - g`.  `FwdOK` asks
`fee e (fwdIn ..) ≤ F e r` for every tile end `e ≤ y` reached from `r`.  `fwdOut F scale y` is the
value at `y`.

`forwardBill`: with `Prices price fee y` and `FwdOK fee F g y scale`, the left-type side bill at
stop `y` is at most `fwdOut F scale y / scale`.  The proof puts `F / scale` on the states of
`leftForward` (`fwdRat`), checks the fixed-point inequality of `fwdLe` (`fixForward`: at most one
tile ends at each position, `uniqueEnd`), and reads the forward sum at position `y`.  One table `F`
whose `FwdOK` holds up to `y1` serves every stop `y ≤ y1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
open _root_.Uniform2754.Forward

/-- The value entering the tile that ends at `e`, from position `r`. -/
def fwdIn (F : ℕ → ℕ → ℕ) (g scale r e : ℕ) : ℕ :=
  (if r = 0 then scale else 0) +
    ∑ r' ∈ range r, if r'+g < _root_.Uniform2754.SideEval.start e then F r r' else 0

/-- The value of the chains that end at `y`. -/
def fwdOut (F : ℕ → ℕ → ℕ) (scale y : ℕ) : ℕ :=
  (if y = 0 then scale else 0) + ∑ r ∈ range y, F y r

/-- The table covers every tile end `e ≤ y`. -/
def FwdOK (fee : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ) (g y scale : ℕ) : Prop :=
  ∀ e r, r < e → e ≤ y → _root_.Uniform2754.SideEval.start e ≤ r+g →
    fee e (fwdIn F g scale r e) ≤ F e r

/-- The table on the states `(position, previous position + g)` of `leftForward`. -/
def fwdRat (F : ℕ → ℕ → ℕ) (g scale : ℕ) (s : ℤ × ℤ) : ℚ :=
  if s = (0,-1) then 1 else
    if 0 ≤ s.2 - g ∧ s.2 - g < s.1 then (F s.1.toNat (s.2-g).toNat : ℚ)/scale else 0

theorem fwdRatNN (F : ℕ → ℕ → ℕ) (g scale : ℕ) (s : ℤ × ℤ) : 0 ≤ fwdRat F g scale s := by
  unfold fwdRat
  split_ifs <;> first | positivity | norm_num

theorem originLe (F : ℕ → ℕ → ℕ) (g scale : ℕ) (s : ℤ × ℤ) : origin s ≤ fwdRat F g scale s := by
  unfold origin fwdRat
  by_cases h : s = (0,-1)
  · simp [h]
  · simp only [if_neg h]
    split_ifs <;> first | positivity | norm_num

theorem rowSum (F : ℕ → ℕ → ℕ) (g scale y r : ℕ) (hr : r ≤ y) (cut : ℤ) (pos : 0 < scale) :
    ∑ l ∈ Icc (-1:ℤ) (y+g), (if l < cut then fwdRat F g scale ((r:ℤ),l) else 0) ≤
      (((if r = 0 then scale else 0) +
        ∑ r' ∈ range r, if (r'+g:ℤ) < cut then F r r' else 0 : ℕ) : ℚ)/scale := by
  have hd : (0:ℚ) < scale := by exact_mod_cast pos
  have split : Icc (-1:ℤ) (y+g) = insert (-1) (Icc 0 ((y:ℤ)+g)) := by
    ext l
    simp only [mem_Icc,mem_insert]
    omega
  rw [split,sum_insert (by simp),Nat.cast_add,add_div]
  refine add_le_add ?_ (le_of_eq ?_)
  · by_cases r0 : r = 0
    · subst r0
      simp only [fwdRat,Nat.cast_zero,if_true,div_self hd.ne']
      split_ifs <;> norm_num
    · have z : fwdRat F g scale ((r:ℤ),-1) = 0 := by
        unfold fwdRat
        have ne : ((r:ℤ),(-1:ℤ)) ≠ (0,-1) := by
          intro e
          have := (Prod.mk.inj e).1
          omega
        rw [if_neg ne]
        dsimp only
        rw [if_neg (by omega)]
      simp only [z,r0,if_false,Nat.cast_zero,zero_div]
      split_ifs <;> rfl
  · set h := fun l : ℤ => if l < cut then fwdRat F g scale ((r:ℤ),l) else 0
    have img : (range r).image (fun r' : ℕ => ((r':ℤ)+g)) ⊆ Icc 0 ((y:ℤ)+g) := by
      intro l hl
      obtain ⟨r',hr',rfl⟩ := mem_image.mp hl
      rw [mem_range] at hr'
      rw [mem_Icc]
      omega
    rw [←sum_subset img]
    · rw [sum_image (fun a _ b _ e => by simpa using e),Nat.cast_sum,sum_div]
      refine sum_congr rfl fun r' hr' => ?_
      have hr'' := mem_range.mp hr'
      simp only [fwdRat]
      have ne : ((r:ℤ),(r':ℤ)+g) ≠ (0,-1) := by
        intro e
        have := (Prod.mk.inj e).2
        omega
      have c1 : 0 ≤ (r':ℤ)+g-g ∧ (r':ℤ)+g-g < (r:ℤ) := by omega
      rw [if_neg ne,if_pos c1,show ((r':ℤ)+g-g).toNat = r' by omega,Int.toNat_natCast]
      split_ifs <;> simp
    · intro l hl nl
      have l0 : 0 ≤ l := (mem_Icc.mp hl).1
      simp only [fwdRat]
      have ne : ((r:ℤ),l) ≠ (0,-1) := by
        intro e
        have := (Prod.mk.inj e).2
        omega
      have nc : ¬ (0 ≤ l - g ∧ l - g < r) := by
        rintro ⟨a,b⟩
        apply nl
        rw [mem_image]
        exact ⟨(l-g).toNat,mem_range.mpr (by omega),by omega⟩
      rw [if_neg ne,if_neg nc]
      split_ifs <;> rfl

theorem fixForward (F fee : ℕ → ℕ → ℕ) (price : Spot → ℚ) (g y scale : ℕ)
    (small : y < 2048) (pos : 0 < scale) (nn : ∀ z, 0 ≤ price z) (ok : Prices price fee y)
    (hF : FwdOK fee F g y scale) :
    ∀ s' ∈ sideStates (g:ℤ) (y:ℤ), origin s' +
      push (sideStates (g:ℤ) (y:ℤ)) (sideMoves (intervals.side y) (slotsHere 1 11) g)
        (sideNext (intervals.side y) g) price (fwdRat F g scale) s' ≤ fwdRat F g scale s' := by
  have hd : (0:ℚ) < scale := by exact_mod_cast pos
  intro s' hs'
  obtain ⟨e,c⟩ := s'
  have hs := mem_product.mp hs'
  simp only [mem_Icc] at hs
  obtain ⟨⟨e0,ey⟩,⟨c0,cy⟩⟩ := hs
  set G := fwdRat F g scale
  set M := sideMoves (intervals.side y) (slotsHere 1 11) (g:ℤ)
  set N := sideNext (intervals.side y) (g:ℤ)
  -- every move into `(e,c)` uses a tile that ends at `e`
  have endAt : ∀ s z, z ∈ M s → N s z = (e,c) → intervals.right z = e ∧ s.1 + g = c := by
    intro s z _ h
    exact ⟨(Prod.mk.inj h).1,(Prod.mk.inj h).2⟩
  unfold push
  by_cases hex : ∃ z0 ∈ slotsHere 1 11, intervals.right z0 = e
  · obtain ⟨z0,m0,r0⟩ := hex
    have uniq : ∀ s z, z ∈ M s → N s z = (e,c) → z = z0 := by
      intro s z hz h
      have hr := (endAt s z hz h).1
      have mz := (mem_filter.mp hz).1
      refine uniqueEnd mz m0 (by omega) (by omega) ?_
      unfold endId
      rw [hr,r0]
    have one : ∀ s, ∑ z ∈ M s, G s * price z * (if N s z = (e,c) then 1 else 0) =
        if z0 ∈ M s ∧ s.1 + g = c then G s * price z0 else 0 := by
      intro s
      by_cases hin : z0 ∈ M s
      · rw [sum_eq_single_of_mem z0 hin]
        · have eq : (N s z0 = (e,c)) ↔ s.1 + g = c := by
            constructor
            · intro h; exact (Prod.mk.inj h).2
            · intro h
              show (intervals.right z0, s.1+g) = (e,c)
              rw [r0,h]
          by_cases hc : s.1 + g = c
          · rw [if_pos (eq.mpr hc),if_pos ⟨hin,hc⟩,mul_one]
          · rw [if_neg (fun h => hc (eq.mp h)),if_neg (fun h => hc h.2),mul_zero]
        · intro z hz ne
          have : N s z ≠ (e,c) := fun h => ne (uniq s z hz h)
          rw [if_neg this,mul_zero]
      · rw [if_neg (fun h => hin h.1)]
        refine sum_eq_zero fun z hz => ?_
        have : N s z ≠ (e,c) := by
          intro h
          apply hin
          rw [←uniq s z hz h]
          exact hz
        rw [if_neg this,mul_zero]
    rw [sum_congr rfl fun s _ => one s]
    unfold sideStates
    rw [sum_product]
    by_cases hc : 0 ≤ c - g ∧ c - g ≤ y
    · rw [sum_eq_single_of_mem (c-g) (mem_Icc.mpr hc)]
      · set r := c - g
        have rc : r + g = c := by omega
        have ne : ((e,c) : ℤ × ℤ) ≠ (0,-1) := by
          intro h
          have := (Prod.mk.inj h).2
          omega
        have oz : origin (e,c) = 0 := by simp [origin,ne]
        rw [oz,zero_add]
        by_cases hreach : (intervals.side y).reaches g r z0
        · have inner : ∀ l ∈ Icc (-1:ℤ) (y+g),
              (if z0 ∈ M (r,l) ∧ (r,l).1 + g = c then G (r,l) * price z0 else 0) =
                (if l < intervals.left z0 then G (r,l) else 0) * price z0 := by
            intro l _
            have memM : z0 ∈ M (r,l) ↔ l < intervals.left z0 := by
              constructor
              · intro h; exact (mem_filter.mp h).2.2
              · intro h; exact mem_filter.mpr ⟨m0,hreach,h⟩
            by_cases hl : l < intervals.left z0
            · rw [if_pos ⟨memM.mpr hl,rc⟩,if_pos hl]
            · rw [if_neg (fun h => hl (memM.mp h.1)),if_neg hl,zero_mul]
          rw [sum_congr rfl inner,←sum_mul]
          obtain ⟨⟨_,rle⟩,lle,adv⟩ := hreach
          change intervals.right z0 ≤ (y:ℤ) at rle
          change intervals.left z0 ≤ r + g at lle
          change r < intervals.right z0 at adv
          have tile := indexTile z0 m0 (by omega)
          have eid : endId z0 = e.toNat := by
            unfold endId
            rw [r0]
          have st : (_root_.Uniform2754.SideEval.start e.toNat : ℤ) = intervals.left z0 := by
            rw [←eid]
            exact tile.2.1
          have rN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hc.1
          have row := rowSum F g scale y r.toNat (by omega) (intervals.left z0) pos
          rw [rN] at row
          have fin : (((if r.toNat = 0 then scale else 0) +
              ∑ r' ∈ range r.toNat, if (r'+g:ℤ) < intervals.left z0 then F r.toNat r' else 0 : ℕ) : ℚ) =
              (fwdIn F g scale r.toNat e.toNat : ℚ) := by
            unfold fwdIn
            congr 2
            refine sum_congr rfl fun r' _ => ?_
            have iff : ((r':ℤ)+g < intervals.left z0) ↔
                r'+g < _root_.Uniform2754.SideEval.start e.toNat := by
              rw [←st]
              constructor <;> intro h <;> omega
            by_cases h : r'+g < _root_.Uniform2754.SideEval.start e.toNat
            · rw [if_pos (iff.mpr h),if_pos h]
            · rw [if_neg (fun h' => h (iff.mp h')),if_neg h]
          rw [fin] at row
          have pr := ok z0 m0 rle (fwdIn F g scale r.toNat e.toNat)
          rw [eid] at pr
          have fe := hF e.toNat r.toNat (by omega) (by omega)
            (by have := st; omega)
          have target : G (e,c) = (F e.toNat r.toNat : ℚ)/scale := by
            simp only [G,fwdRat]
            rw [if_neg ne,if_pos (by omega)]
          rw [target]
          calc (∑ l ∈ Icc (-1:ℤ) (y+g), if l < intervals.left z0 then G (r,l) else 0) * price z0
              ≤ (fwdIn F g scale r.toNat e.toNat : ℚ)/scale * price z0 :=
                mul_le_mul_of_nonneg_right row (nn z0)
            _ = price z0 * (fwdIn F g scale r.toNat e.toNat : ℚ) / scale := by ring
            _ ≤ (fee e.toNat (fwdIn F g scale r.toNat e.toNat) : ℚ) / scale :=
                div_le_div_of_nonneg_right pr hd.le
            _ ≤ (F e.toNat r.toNat : ℚ)/scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast fe) hd.le
        · have z : ∀ l ∈ Icc (-1:ℤ) (y+g),
              (if z0 ∈ M (r,l) ∧ (r,l).1 + g = c then G (r,l) * price z0 else 0) = 0 := by
            intro l _
            rw [if_neg]
            intro h
            exact hreach (mem_filter.mp h.1).2.1
          rw [sum_eq_zero z]
          exact fwdRatNN F g scale _
      · intro r _ nr
        refine sum_eq_zero fun l _ => ?_
        rw [if_neg]
        intro h
        exact nr (by have := h.2; simp only at this; omega)
    · rw [sum_eq_zero]
      · simpa using originLe F g scale (e,c)
      intro r hr
      refine sum_eq_zero fun l _ => ?_
      rw [if_neg]
      intro h
      have := h.2
      simp only at this
      rw [mem_Icc] at hr
      exact hc ⟨by omega,by omega⟩
  · rw [sum_eq_zero]
    · simpa using originLe F g scale (e,c)
    intro s _
    refine sum_eq_zero fun z hz => ?_
    have : N s z ≠ (e,c) := by
      intro h
      exact hex ⟨z,(mem_filter.mp hz).1,(endAt s z hz h).1⟩
    rw [if_neg this,mul_zero]

/-- **Left-type bills from a forward table.** -/
theorem forwardBill (F fee : ℕ → ℕ → ℕ) (price : Spot → ℚ) (g y scale n : ℕ)
    (small : y < 2048) (pos : 0 < scale) (nn : ∀ z, 0 ≤ price z) (ok : Prices price fee y)
    (hF : FwdOK fee F g y scale) :
    sideReplay (intervals.side y) (slotsHere 1 11) g y price n (-1) 0 ≤
      (fwdOut F scale y : ℚ)/scale := by
  have hd : (0:ℚ) < scale := by exact_mod_cast pos
  rw [leftForward intervals (slotsHere 1 11) (g:ℤ) price (by omega) (by omega) le_rfl n]
  have b := fwdLe nn origin (fwdRat F g scale) (fun s _ => fwdRatNN F g scale s)
    (fixForward F fee price g y scale small pos nn ok hF) n
  refine le_trans (sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_right (b s hs) (by unfold atStop; split_ifs <;> norm_num)) ?_
  unfold sideStates
  rw [sum_product,sum_eq_single_of_mem (y:ℤ) (mem_Icc.mpr ⟨by omega,le_rfl⟩)]
  · have row := rowSum F g scale y y le_rfl ((y:ℤ)+g+1) pos
    have lhs : ∑ l ∈ Icc (-1:ℤ) (y+g), fwdRat F g scale ((y:ℤ),l) * atStop y ((y:ℤ),l) =
        ∑ l ∈ Icc (-1:ℤ) (y+g), (if l < (y:ℤ)+g+1 then fwdRat F g scale ((y:ℤ),l) else 0) := by
      refine sum_congr rfl fun l hl => ?_
      rw [mem_Icc] at hl
      simp only [atStop,if_true,mul_one]
      rw [if_pos (by omega)]
    rw [lhs]
    refine row.trans (le_of_eq ?_)
    unfold fwdOut
    congr 3
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [if_pos (by omega)]
  · intro r _ ne
    refine sum_eq_zero fun l _ => ?_
    simp [atStop,ne]

#print axioms rowSum
#print axioms fixForward
#print axioms forwardBill
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
