import Uniform2754IncompleteAreaWindowCheck
import Uniform2754IncompleteAreaWideCounts
import Uniform2754IncompleteAreaGenerated
/-!
The area sides on a window of stops: `areaSideLe` bounds `areaSide` for every lane `l < t` and
stop `y` of the window `Win.Area` by the digit `(y-s0)·t+l` of the first output (if `m l = 0`) or
the second, given `Grid` and the one Boolean `check gap A B`.  The cost masks the input to the lanes
active at the level of the endpoint (`maskDigit`), so lanes of one window may start at different
levels.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval.Wide
  (vec digit Below ones guard guardIff digitVec vecDigit vecBound vecBelow digitHigh same plus
    times shiftDigit seedEq digitSeed guardNarrow packedProduct roundUpEq laneSum areaBank
    areaQuot product roundUp upward upLe basicPos)
open _root_.Uniform2754.SideEval (decode decodeBack endpoint)
open _root_.Uniform2754.SideEval.Wide.Win (Area)
open _root_.Uniform2754.SideEval.Wide.Win.Area (checkSplit digitShr digitMod belowMod belowShr)

variable {b : Area}

/-- The units of lane `l` at distance `d` from the endpoint of `(j,x)`. -/
def laneUnits (b : Area) (j x l d : ℕ) :=
  areaUnits b.L b.h (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) (b.I l) (b.E l)

theorem bankVec (g : b.Grid) (j x : ℕ) (hj : j ≤ 10) :
    b.bank j = vec b.w (2048*b.t) (fun i => laneUnits b j x (i%b.t) (i/b.t)) := by
  have hw : 17 ≤ b.t*b.w := by
    have := g.room
    have := Nat.mul_le_mul_right b.w (show 1 ≤ b.t from g.lanes)
    omega
  have st : ∀ t, b.stack j t = ∑ l ∈ range t,
      (vec (b.t*b.w) 2048 (fun d => laneUnits b j x l d) <<< (l*b.w)) := by
    intro t
    induction t with
    | zero => simp [Area.stack]
    | succ t ih =>
      rw [Area.stack,sum_range_succ,ih,bankEq hw (le_refl _) g.pos _ _ j x hj b.h g.layers]
      rfl
  rw [Area.bank,st,laneSum g.lanes (fun l d => laneUnits b j x l d)]

theorem unitsLe (g : b.Grid) (j x l d : ℕ) (hj : j ≤ 10) :
    laneUnits b j x l d ≤ Area.unitBound b.L (b.I l) (b.E l) j b.h := by
  unfold laneUnits
  have key : ∀ h', (∀ i < h', b.L*2^i ≤ 2048) →
      areaUnits b.L h' (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) (b.I l) (b.E l) ≤
        Area.unitBound b.L (b.I l) (b.E l) j h' := by
    intro h' lay
    induction h' with
    | zero => simp [areaUnits,Area.unitBound]
    | succ i ih =>
      rw [areaUnits,sum_range_succ,Area.unitBound]
      have li := lay i (Nat.lt_succ_self _)
      refine Nat.add_le_add ?_ ?_
      · simpa [areaUnits] using ih (fun k hk => lay k (Nat.lt_succ_of_lt hk))
      have mass := massDigit b.L j i x d hj
      have ends := endsDigit b.L j i x d hj
      have small : (b.L:ℤ)*size i+1 ≤ 2049 := by
        simp only [size]
        exact_mod_cast (show b.L*2^i+1 ≤ 2049 by omega)
      have le := endsLe b.L (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i g.pos small
      dsimp only at mass ends le ⊢
      generalize layerMass (11+i-j) _ _ = M at mass le ⊢
      generalize endCount _ _ _ _ = C at ends le ⊢
      have mb : M ≤ (b.L*2^i+1)*(areaQuot j i+1) := by
        rw [mass]
        generalize (Uniform2754.SideEval.Wide.phase d i +
          (2049 - Uniform2754.SideEval.Wide.areaSpan j i)) % 2049 = a
        generalize b.L*2^i = N
        generalize areaQuot j i = q
        have : min (N+1-a) (Uniform2754.SideEval.Wide.areaSpan j i) +
            min (N+1) (a+Uniform2754.SideEval.Wide.areaSpan j i-2049) ≤ N+1 := by
          have := Uniform2754.SideEval.Wide.spanLt j i
          omega
        nlinarith
      calc (M-C)*b.I l j i + C*b.E l j i
          ≤ M*b.I l j i + M*b.E l j i :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ le)
        _ = M*(b.I l j i+b.E l j i) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ mb
  exact key b.h g.layers

theorem unitsSmall (g : b.Grid) (j x l d : ℕ) (hj : j ≤ 10) (hl : l < b.t) :
    laneUnits b j x l d < 2^b.w :=
  (unitsLe g j x l d hj).trans_lt (g.units l hl j hj)

/-- The digits of `delta` are the lane units less the offset. -/
theorem deltaDigit (g : b.Grid) {j i : ℕ} (x : ℕ) (hj : j ≤ 10) (hi : i < 2048*b.t) :
    digit b.w i (b.delta j) + b.base0 j = laneUnits b j x (i%b.t) (i/b.t) := by
  have hw : 0 < b.w := by have := g.room; omega
  obtain ⟨ok,sum⟩ := g.delta j hj
  obtain ⟨lim,bd⟩ := (guardIff hw g.bank).mp ok
  have dv : b.delta j = vec b.w (2048*b.t) (fun i => digit b.w i (b.delta j)) := by
    rw [vecDigit]; exact (Nat.mod_eq_of_lt lim).symm
  have off := g.offset j hj
  have small (i) (_ : i < 2048*b.t) : digit b.w i (b.delta j) + b.base0 j < 2^b.w := by
    have := bd i; omega
  have bv : b.bank j = vec b.w (2048*b.t) (fun i => digit b.w i (b.delta j) + b.base0 j) := by
    rw [←sum,Uniform2754.SideEval.Wide.onesEq b.w _ hw,times]
    conv_lhs => arg 1; rw [dv]
    rw [plus]
    simp
  have e := congrArg (digit b.w i) bv
  rw [digitVec small hi,bankVec g j x hj,
    digitVec (fun i _ => unitsSmall g j x (i%b.t) (i/b.t) hj (Nat.mod_lt _ g.lanes)) hi] at e
  exact e.symm

theorem deltaBelow (g : b.Grid) (j : ℕ) (hj : j ≤ 10) : Below b.w (2^b.len) (b.delta j) := by
  have hw : 0 < b.w := by have := g.room; omega
  exact ((guardIff hw g.bank).mp (g.delta j hj).1).2

theorem sliceBelow (g : b.Grid) (e j : ℕ) (hj : j ≤ 10) : Below b.w (2^b.len) (b.slice e j) := by
  unfold Area.slice
  rw [Area.deltaAtEq b hj]
  exact belowMod (by positivity) (belowShr (((deltaBelow g j hj).shift (by positivity)) _) _) _

theorem sliceAt (g : b.Grid) {j x e y l : ℕ} (hj : j ≤ 10) (hl : l < b.t)
    (hy0 : b.s0 ≤ y) (hy : y < b.s0+b.k) (he : e ≤ y) :
    digit b.w ((y-b.s0)*b.t+l) (b.slice e j) + b.base0 j = laneUnits b j x l (y-e) := by
  have top := g.top
  have idx : (y-b.s0)*b.t+l < b.size := by
    unfold Area.size
    have := Nat.mul_le_mul_right b.t (show y-b.s0+1 ≤ b.k by omega)
    rw [Nat.succ_mul] at this
    omega
  unfold Area.slice
  rw [digitMod _ _ _ idx,digitShr,shiftDigit]
  have e1 : (y-b.s0)*b.t+l+(b.s0+2048-e)*b.t = (y-e)*b.t+l+2048*b.t := by
    have s : (y-b.s0)+(b.s0+2048-e) = (y-e)+2048 := by omega
    calc (y-b.s0)*b.t+l+(b.s0+2048-e)*b.t = ((y-b.s0)+(b.s0+2048-e))*b.t+l := by ring
      _ = _ := by rw [s]; ring
  rw [e1,if_pos (Nat.le_add_left _ _),Nat.add_sub_cancel,Area.deltaAtEq b hj]
  have lt : (y-e)*b.t+l < 2048*b.t := by
    have := Nat.mul_le_mul_right b.t (show y-e+1 ≤ 2048 by omega)
    rw [Nat.succ_mul] at this
    omega
  rw [deltaDigit g x hj lt]
  have q : ((y-e)*b.t+l)/b.t = y-e := by
    rw [mul_comm,Nat.mul_add_div g.lanes,Nat.div_eq_of_lt hl,add_zero]
  have r : ((y-e)*b.t+l)%b.t = l := by
    rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
  rw [q,r]

theorem maskSmall (b : Area) (j i : ℕ) :
    (if b.m (i % b.t) ≤ j then 2^b.w - 1 else 0) < 2^b.w := by
  have : 0 < 2^b.w := by positivity
  split <;> omega

/-- The input masked to the lanes active at level `j`. -/
theorem maskVec (g : b.Grid) {j z : ℕ} (hj : j ≤ 10) (lim : z < 2^(b.size*b.w)) :
    z &&& b.maskAt j =
      vec b.w b.size (fun i => if b.m (i % b.t) ≤ j then digit b.w i z else 0) := by
  have hw : 0 < b.w := by have := g.room; omega
  rw [Area.maskAtEq b hj,Area.mask]
  conv_lhs => lhs; rw [←(vecDigit b.w b.size z).trans (Nat.mod_eq_of_lt lim)]
  rw [_root_.Uniform2754.SideEval.Wide.band (f := fun i => digit b.w i z)
    (hf := fun _ _ => Nat.mod_lt _ (by positivity)) (hg := fun i _ => maskSmall b j i)]
  congr 1
  funext i
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (show 0 < 2^b.w by positivity))
  · exact Nat.and_zero _

theorem maskDigit (g : b.Grid) {j z i : ℕ} (hj : j ≤ 10) (lim : z < 2^(b.size*b.w))
    (hi : i < b.size) :
    digit b.w i (z &&& b.maskAt j) = if b.m (i % b.t) ≤ j then digit b.w i z else 0 := by
  rw [maskVec g hj lim,digitVec _ hi]
  intro i _
  split
  · exact Nat.mod_lt _ (by positivity)
  · positivity

theorem maskFits (g : b.Grid) {e z : ℕ} (ok : b.fits e z = true) :
    b.fits e (z &&& b.maskAt (decode e).1) = true := by
  have hw : 0 < b.w := by have := g.room; omega
  have hk : b.work ≤ b.w := by have := g.room; omega
  unfold Area.fits at ok ⊢
  obtain ⟨lim,bd⟩ := (guardIff hw hk).mp ok
  refine (guardIff hw hk).mpr ⟨lt_of_le_of_lt Nat.and_le_left lim,?_⟩
  have hj : (decode e).1 ≤ 10 := Nat.sub_le _ _
  rw [maskVec g hj lim]
  apply vecBelow hk
  intro i _
  split
  · exact bd i
  · positivity

theorem valLt (g : b.Grid) {e z : ℕ} (he : 0 < e) (small : e < 2048)
    (ok : b.fits e z = true) {i : ℕ} (hi : i < b.size) :
    (b.coef e).1*digit b.w i z +
        (b.coef e).2*(b.base0 (decode e).1*digit b.w i z +
          digit b.w i z*digit b.w i (b.slice e (decode e).1)) + (2^b.shift-1) <
      2^(b.work+10+b.shift) := by
  have hw : 0 < b.w := by have := g.room; omega
  have hk : b.work ≤ b.w := by have := g.room; omega
  have zb := ((guardIff hw hk).mp ok).2 i
  have ub := sliceBelow g e (decode e).1 (Nat.sub_le _ _) i
  have coef := g.coef e small he
  generalize digit b.w i (b.slice e (decode e).1) = u at ub ⊢
  generalize digit b.w i z = v at zb ⊢
  generalize b.base0 (decode e).1 = o at coef ⊢
  have c : (b.coef e).1 + (b.coef e).2*(o+u) ≤ 2^(b.shift+10) :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show o+u ≤ o+(2^b.len-1) by omega)) _) coef
  have eq : (b.coef e).1*v + (b.coef e).2*(o*v+v*u) = v*((b.coef e).1 + (b.coef e).2*(o+u)) := by
    ring
  rw [eq]
  have m := Nat.mul_le_mul (show v ≤ 2^b.work-1 by omega) c
  have p2 : 2^(b.work+10+b.shift) = 2^b.work*2^(b.shift+10) := by
    rw [←pow_add]; congr 1; omega
  have p4 : 0 < 2^b.work := by positivity
  have p5 : 2^b.shift ≤ 2^(b.shift+10) := Nat.pow_le_pow_right (by decide) (by omega)
  have p6 : 2^(b.shift+10) ≤ 2^b.work*2^(b.shift+10) := Nat.le_mul_of_pos_left _ p4
  have p7 : (2^b.work-1)*2^(b.shift+10) = 2^b.work*2^(b.shift+10) - 2^(b.shift+10) := by
    rw [Nat.sub_mul,one_mul]
  rw [p2]
  have p1 : 0 < 2^b.shift := by positivity
  omega

/-- The digit of the window cost before the mask, for the input `z`. -/
theorem costDigit (g : b.Grid) {e z i : ℕ} (he : 0 < e) (small : e < 2048)
    (ok : b.fits e z = true) (hi : i < b.size) :
    digit b.w i (roundUp b.w b.size (b.work+10) b.shift
      ((b.coef e).1*z + (b.coef e).2*(b.base0 (decode e).1*z +
        product b.w b.size b.work (b.slice e (decode e).1) z 0 b.len))) =
      ((b.coef e).1*digit b.w i z + (b.coef e).2*(b.base0 (decode e).1*digit b.w i z +
        digit b.w i z*digit b.w i (b.slice e (decode e).1)) + (2^b.shift-1)) / 2^b.shift := by
  have hw : 0 < b.w := by have := g.room; omega
  have hk : b.work ≤ b.w := by have := g.room; omega
  have hj : (decode e).1 ≤ 10 := Nat.sub_le _ _
  obtain ⟨lim,bound⟩ := (guardIff hw hk).mp ok
  let u := fun i => digit b.w i (b.slice e (decode e).1)
  have sv : b.slice e (decode e).1 = vec b.w b.size u := by
    rw [vecDigit]
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))).symm
  have hu (i) (_ : i < b.size) : u i < 2^(0+b.len) := by
    rw [zero_add]; exact sliceBelow g e _ hj i
  have prod := packedProduct hw hk (by rw [zero_add]; exact g.bank) hu
    (fun _ _ => Nat.mod_one _) (le_refl _) ok
  rw [←sv] at prod
  have zv : z = vec b.w b.size (fun i => digit b.w i z) := by
    rw [vecDigit]; exact (Nat.mod_eq_of_lt lim).symm
  have val (i) (_ : i < b.size) :
      (b.coef e).1*digit b.w i z + (b.coef e).2*(b.base0 (decode e).1*digit b.w i z +
        digit b.w i z*u i) + (2^b.shift-1) < 2^(b.work+10+b.shift) :=
    valLt g he small ok (by assumption)
  have comb : (b.coef e).1*z + (b.coef e).2*(b.base0 (decode e).1*z +
      vec b.w b.size (fun i => digit b.w i z * u i)) =
      vec b.w b.size (fun i => (b.coef e).1*digit b.w i z + (b.coef e).2*(b.base0 (decode e).1*
        digit b.w i z + digit b.w i z*u i)) := by
    conv_lhs => arg 1; arg 2; rw [zv]
    conv_lhs => arg 2; arg 2; arg 1; arg 2; rw [zv]
    rw [times,times,plus,times,plus]
  rw [prod,comb,roundUpEq hw (by have := g.wide; omega) val]
  have big (i) (hi : i < b.size) :
      ((b.coef e).1*digit b.w i z + (b.coef e).2*(b.base0 (decode e).1*digit b.w i z +
        digit b.w i z*u i) + (2^b.shift-1)) / 2^b.shift < 2^b.w := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
    exact (val i hi).trans_le (Nat.pow_le_pow_right (by decide) (by have := g.wide; omega))
  rw [digitVec big hi]

theorem costBelow (g : b.Grid) {e z : ℕ} (he : 0 < e) (small : e < 2048)
    (ok : b.fits e z = true) : Below b.w (2^(b.work+10)) (b.cost e z) := by
  have ok' := maskFits g ok
  unfold Area.cost
  dsimp only
  generalize z &&& b.maskAt (decode e).1 = u at ok' ⊢
  intro i
  by_cases hi : i < b.size
  · rw [costDigit g he small ok' hi,Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
    exact valLt g he small ok' hi
  have hw : 0 < b.w := by have := g.room; omega
  have lim : roundUp b.w b.size (b.work+10) b.shift
      ((b.coef e).1*u + (b.coef e).2*(b.base0 (decode e).1*u +
        product b.w b.size b.work (b.slice e (decode e).1) u 0 b.len)) < 2^(b.size*b.w) := by
    unfold roundUp
    refine lt_of_le_of_lt Nat.and_le_right ?_
    have : Uniform2754.SideEval.Wide.ones b.w b.size * ((1 <<< (b.work+10))-1) =
        vec b.w b.size (fun _ => (1 <<< (b.work+10))-1) := by
      rw [Uniform2754.SideEval.Wide.onesEq b.w b.size hw,mul_comm,times]
      simp
    rw [this]
    refine vecBound fun _ _ => ?_
    rw [Nat.shiftLeft_eq,one_mul]
    have : 2^(b.work+10) ≤ 2^b.w := Nat.pow_le_pow_right (by decide) (by have := g.room; omega)
    have : 0 < 2^(b.work+10) := by positivity
    omega
  rw [digitHigh lim (by omega)]
  positivity

/-- Rounding the price and the price per unit separately, then the sum up by `2^s`. -/
theorem feeRound {a1 a2 Q U v z s : ℕ} (h2 : 0 < a2) (hQ : 0 < Q) (hv : v ≤ z) :
    (a1*(Q+U)*v + a2*Q - 1) / (a2*Q) ≤
      (upward (a1*2^s) a2*z + upward (a1*2^s) (a2*Q)*(z*U) + (2^s-1)) / 2^s := by
  have den := Nat.mul_pos h2 hQ
  have hs : 0 < 2^s := by positivity
  have f := (upLe (a := a1*2^s) h2).mp (Nat.le_refl _)
  have g := (upLe (a := a1*2^s) den).mp (Nat.le_refl _)
  let x := upward (a1*2^s) a2*z + upward (a1*2^s) (a2*Q)*(z*U)
  have y := (upLe (a := x) hs).mp (Nat.le_refl _)
  have r : (x + (2^s-1)) / 2^s = upward x (2^s) := by
    unfold upward; congr 1; omega
  change _ ≤ (x + (2^s-1)) / 2^s
  rw [r]
  change upward (a1*(Q+U)*v) (a2*Q) ≤ _
  rw [upLe den]
  apply le_of_mul_le_mul_right _ hs
  calc a1*(Q+U)*v*2^s ≤ a1*(Q+U)*z*2^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
    _ = a1*2^s*(Q*z) + a1*2^s*(z*U) := by ring
    _ ≤ upward (a1*2^s) a2*a2*(Q*z) + upward (a1*2^s) (a2*Q)*(a2*Q)*(z*U) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ f) (Nat.mul_le_mul_right _ g)
    _ = x*(a2*Q) := by unfold x; ring
    _ ≤ upward x (2^s)*2^s*(a2*Q) := Nat.mul_le_mul_right _ y
    _ = _ := by ring

/-- One lane at one stop of the window. -/
def areaLane (b : Area) (l y gap : ℕ) : _root_.Uniform2754.SideEval.Wide.Win.Lane where
  w := b.w
  index := (y-b.s0)*b.t+l
  last := b.last
  stop := y
  gap := gap
  scale := b.scale
  seed := b.seed
  B := 2^(b.work+10)
  U := 2^b.work
  cost := b.cost
  fits := b.fits
  f := areaFee (b.m l) b.L b.h b.p b.Q (b.I l) (b.E l) y

theorem seedSmall (g : b.Grid) (r : ℕ) :
    b.scale*Uniform2754.SideEval.Wide.ones b.w b.t < 2^(b.t*b.w) ∧ Below b.w (2^b.work) (b.scale*Uniform2754.SideEval.Wide.ones b.w b.t) := by
  have hw : 0 < b.w := by have := g.room; omega
  have small : b.scale < 2^b.work := Nat.pow_lt_pow_right (by decide) g.scale
  have big : b.scale < 2^b.w :=
    small.trans_le (Nat.pow_le_pow_right (by decide) (by have := g.room; omega))
  rw [seedEq hw]
  exact ⟨vecBound fun _ _ => big,vecBelow (by have := g.room; omega) fun _ _ => small⟩

theorem laneValid (g : b.Grid) {l y : ℕ} (hl : l < b.t) (hy0 : b.s0 ≤ y) (hy : y < b.s0+b.k)
    (gap : ℕ) : (areaLane b l y gap).Valid := by
  have top := g.top
  have stops := g.stops
  have hw : 0 < b.w := by have := g.room; omega
  have hk : b.work ≤ b.w := by have := g.room; omega
  have lastLt : b.last < 2048 := by unfold Area.last; omega
  have seedBelow (r : ℕ) : Below b.w (2^(b.work+10)) (b.seed r) := by
    unfold Area.seed
    split
    · intro i
      have := ((seedSmall g r).2.shift (by positivity) ((r-b.s0)*b.t)) i
      exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact _root_.Uniform2754.SideEval.Wide.Win.Area.belowZero (by positivity)
  refine ⟨lastLt,by dsimp only [areaLane]; unfold Area.last; omega,by dsimp only [areaLane]; positivity,
    ?_,seedBelow,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [areaLane]
    have : b.last+1 ≤ 2^11 := by have := lastLt; norm_num; omega
    refine (Nat.mul_le_mul_right _ this).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := g.room; omega)
  · dsimp only [areaLane]
    unfold Area.seed
    rw [if_pos ⟨hy0,hy⟩,shiftDigit,if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      digitSeed (scale := b.scale) hw hl ((Nat.pow_lt_pow_right (by decide) g.scale).trans_le
        (Nat.pow_le_pow_right (by decide) (by have := g.room; omega)))]
  · dsimp only [areaLane]
    unfold Area.fits Area.seed
    rw [if_pos ⟨by unfold Area.last; omega,by unfold Area.last; omega⟩,guardIff hw hk]
    obtain ⟨lim,bd⟩ := seedSmall g b.last
    refine ⟨?_,bd.shift (by positivity) _⟩
    rw [Nat.shiftLeft_eq,Area.size]
    have e : b.k = (b.last-b.s0)+1 := by unfold Area.last; omega
    calc b.scale*Uniform2754.SideEval.Wide.ones b.w b.t*2^((b.last-b.s0)*b.t*b.w)
        < 2^(b.t*b.w)*2^((b.last-b.s0)*b.t*b.w) :=
          Nat.mul_lt_mul_of_pos_right lim (by positivity)
      _ = 2^(b.k*b.t*b.w) := by rw [←pow_add,e]; congr 1; ring
  · intro e _ z ok
    exact ((guardIff hw hk).mp ok).2
  · intro e _ x z le bd ok
    exact guardNarrow hw hk le bd ok
  · intro e pos le z ok
    exact costBelow g pos (lt_of_le_of_lt le lastLt) ok
  intro e pos le z ok v hv
  dsimp only [areaLane] at le ok hv ⊢
  have small : e < 2048 := by have : y ≤ b.last := by unfold Area.last; omega
                              omega
  unfold areaFee
  dsimp only
  split
  · rename_i age
    have hi : (y-b.s0)*b.t+l < b.size := by
      unfold Area.size
      have := Nat.mul_le_mul_right b.t (show y-b.s0+1 ≤ b.k by omega)
      rw [Nat.succ_mul] at this
      omega
    have hk : b.work ≤ b.w := by have := g.room; omega
    have lim := ((guardIff hw hk).mp ok).1
    have md : ((y-b.s0)*b.t+l) % b.t = l := by
      rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
    unfold Area.cost
    dsimp only
    have hj : (decode e).1 ≤ 10 := Nat.sub_le _ _
    rw [costDigit g pos small (maskFits g ok) hi,maskDigit g hj lim hi,md,if_pos age]
    have mix : b.base0 (decode e).1*digit b.w ((y-b.s0)*b.t+l) z +
        digit b.w ((y-b.s0)*b.t+l) z*digit b.w ((y-b.s0)*b.t+l) (b.slice e (decode e).1) =
        digit b.w ((y-b.s0)*b.t+l) z*(digit b.w ((y-b.s0)*b.t+l) (b.slice e (decode e).1) +
          b.base0 (decode e).1) := by ring
    rw [mix,sliceAt g (j := (decode e).1) (x := (decode e).2) (Nat.sub_le _ _) hl hy0 hy le]
    have back := decodeBack pos small
    have yy : (2*(decode e).2+1)*2^(10-(decode e).1)+(y-e) = y := by
      have ep : _root_.Uniform2754.SideEval.endpoint (decode e).1 (decode e).2 =
          (2*(decode e).2+1)*2^(10-(decode e).1) := rfl
      rw [←ep,back]
      omega
    unfold laneUnits
    rw [yy]
    exact feeRound (basicPos _ _ _) g.Qpos hv
  exact Nat.zero_le _

theorem areaSideLe (g : b.Grid) {l y : ℕ} (hl : l < b.t) (hy0 : b.s0 ≤ y) (hy : y < b.s0+b.k)
    {gap A B : ℕ} (ok : b.check gap A B = true) :
    areaSide (b.m l) b.L b.h b.p b.Q (b.I l) (b.E l) gap y b.scale ≤
      digit b.w ((y-b.s0)*b.t+l) (if b.m l = 0 then A else B) := by
  have v := laneValid g hl hy0 hy gap
  obtain ⟨flag,roots⟩ := checkSplit ok
  have done : (areaLane b l y gap).checked := by
    simpa [_root_.Uniform2754.SideEval.Wide.Win.Lane.checked,
      _root_.Uniform2754.SideEval.Wide.Win.Lane.row,areaLane] using flag
  have out : (areaLane b l y gap).outputs = (A,B) := by
    simpa [_root_.Uniform2754.SideEval.Wide.Win.Lane.outputs,
      _root_.Uniform2754.SideEval.Wide.Win.Lane.row,areaLane] using roots
  unfold areaSide
  split
  · rename_i m0
    have h := _root_.Uniform2754.SideEval.Wide.Win.Lane.firstRoot v done
    rw [out] at h
    exact h
  rename_i m0
  have zero : ∀ v, (areaLane b l y gap).f 1024 v = 0 := by
    intro v
    have e : (decode 1024).1 = 0 := by decide
    simp only [areaLane,areaFee,e]
    rw [if_neg (by omega)]
  have h := _root_.Uniform2754.SideEval.Wide.Win.Lane.secondRoot v done zero
  rw [out] at h
  exact h

#print axioms areaSideLe
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
