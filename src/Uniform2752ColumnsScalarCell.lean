import Uniform2752FinalPProductAssemblyC
import Uniform2752FinalPHfeeExpand
import Uniform2752FinalPDiagLemmas
import Uniform2752FinalPFromDrawsOffsetATrue
import Uniform2752FinalPProductCellBoundsB
import Alias29Settled
/-!
# A scalar cell from the two public literals (Columns §2)

At every cell (k,i): `literalMean k i ≤ …` and `literalFee`, the literal ratios
`m = dyad a / u^q`, `f = dyad d / u^q` of `literal k i`, satisfy

    T(0) ≤ C m,        T(width) ≤ C f,       T(θ) = rd k i (ordFeeAt θ)        (2)

(`T0_le`, `Twidth_le`: `firstCellRate selectedPlan`, `cellDirect`, `trueDirectFee_le`, and the
per-cell literal comparison inside `checkedMean`/`checkedDirect` at `fullTable`).

`scalarCell k i : CellDataC k i`: one root of weight 1, ν uniform on `Bucket q`,
Z = C · ordinaryMass, a = 1, b = 0, t16 = width, lanes m below 16 and f from 16, `st` false,
and the zero page (V = Cst = 0, G = 0, offers with payment 0 and no items). Every field is
proved: no open input. `scalarCell_meanRoot`, `scalarCell_feeRoot`: the readouts are m and f.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.ScalarCell
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

instance (n : ℕ) : Nonempty (Bucket n) :=
  ⟨fun _ => ((⟨0, by norm_num⟩, ⟨0, by positivity⟩), ⟨0, by positivity⟩)⟩

/-- The uniform law on buckets. -/
def bucketLaw (n : ℕ) : Short2755.Primary.RateAudit.Law (Bucket n) where
  wt := fun _ => 1 / Fintype.card (Bucket n)
  pos := fun _ => by positivity
  unit := by
    have h : (0:ℚ) < Fintype.card (Bucket n) := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem ev_bucketLaw (n : ℕ) (g : Bucket n → ℚ) : (bucketLaw n).ev g = avg g := by
  unfold Short2755.Primary.RateAudit.Law.ev bucketLaw avg
  rw [← mul_sum]; ring

theorem mass_nonneg (k : Fin 3) {n : ℕ} (a : Bucket n) : 0 ≤ ordinaryMass k a := by
  unfold ordinaryMass avg
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  unfold Masks.ind; split_ifs <;> norm_num

/-- The score `X = C · ordinaryMass`. -/
def Z (k : Fin 3) (n : ℕ) : Bucket n → ℚ := fun a => Load.unitCap k * ordinaryMass k a

theorem Z_nonneg (k : Fin 3) (n : ℕ) (a : Bucket n) : 0 ≤ Z k n a :=
  mul_nonneg (Load.capPos k) (mass_nonneg k a)

theorem fee1_eq (k : Fin 3) (i : Fin 28) (θ : ℚ) :
    fee1 (bucketLaw (i.val+1)) (Z k (i.val+1)) θ = rd k i (ordFeeAt θ) := by
  rw [rd_ordFeeAt]; unfold fee1; rw [ev_bucketLaw]; rfl

theorem fee1_anti (k : Fin 3) (n : ℕ) {θ θ' : ℚ} (h0 : 0 ≤ θ) (h : θ ≤ θ') :
    fee1 (bucketLaw n) (Z k n) θ' ≤ fee1 (bucketLaw n) (Z k n) θ := by
  unfold fee1 Short2755.Primary.RateAudit.Law.ev
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    (Draw2754P.DiagLemmas.fee_antitone h0 h (Z_nonneg k n c)) ((bucketLaw n).pos c)

/-! ### (2) from the literals -/

/-- `m = dyad a / u^q`. -/
def mLit (k : Fin 3) (i : Fin 28) : ℚ := dyad (literal k.val i.val).1 / (Event.width k:ℚ)^(i.val+1)
/-- `f = dyad d / u^q`. -/
def fLit (k : Fin 3) (i : Fin 28) : ℚ := dyad (literal k.val i.val).2 / (Event.width k:ℚ)^(i.val+1)

theorem quoteFirst_le (k : Fin 3) (i : Fin 28) :
    quoteFirst candidatePlan k i ≤ Load.unitCap k * mLit k i := by
  have e := initialBill _ _ 0 (fullTable k i).fits (by decide)
  rw [(fullTable k i).values.1] at e
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)

theorem quoteOwners_le (k : Fin 3) (i : Fin 28) :
    quoteOwners candidatePlan k i ≤ Load.unitCap k * fLit k i := by
  have e := initialBill _ _ 16 (fullTable k i).fits (by decide)
  rw [(fullTable k i).values.2] at e
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)

theorem T0_le (k : Fin 3) (i : Fin 28) : rd k i (ordFeeAt 0) ≤ Load.unitCap k * mLit k i := by
  have h := firstCellRate (k := k) selectedPlan i
  have e : tableRead Load.linearFee k i = repairRate k i + rd k i (ordFeeAt 0) := by
    rw [tableRead_eq, ← rd_first_eq, ← repair_read]
    exact rd_add k i (fun p => p.repair) (fun p => p.first)
  rw [e] at h
  linarith [quoteFirst_le k i]

theorem Twidth_le (k : Fin 3) (i : Fin 28) :
    rd k i (ordFeeAt Moment.width) ≤ Load.unitCap k * fLit k i := by
  have h1 : tableRead Draw2754P.trueDirectFee k i ≤ tableRead Load.directFee k i := by
    unfold tableRead
    exact avgMono fun b => Draw2754P.trueDirectFee_le _
  have h2 : tableRead Load.directFee k i ≤ repairRate k i + quoteOwners candidatePlan k i :=
    cellDirect k (Nat.succ_pos i.val) i.isLt (selectedPlan.nz k i) (selectedPlan.step k i)
      (selectedPlan.last k i)
  have e : tableRead Draw2754P.trueDirectFee k i = repairRate k i + rd k i (ordFeeAt Moment.width) := by
    rw [tableRead_eq, ← ordFee0_eq_at, ← repair_read]
    exact rd_add k i (fun p => p.repair) (fun p => Draw2754P.ordFee0 p)
  rw [e] at h1
  linarith [quoteOwners_le k i]

/-! ### The cell -/

/-- Lanes: `m` below 16, `f` from 16. -/
def lanes (k : Fin 3) (i : Fin 28) : ℕ → ℚ := fun r => if r < 16 then mLit k i else fLit k i

theorem width_pos : (0:ℚ) < Moment.width := by decide +kernel

theorem Th_nonneg (r : ℕ) : 0 ≤ Th Moment.width r := by
  unfold Th; split_ifs
  · exact le_rfl
  · have := width_pos; positivity

theorem width_le_Th {r : ℕ} (hr : 16 ≤ r) : Moment.width ≤ Th Moment.width r := by
  unfold Th
  rw [if_neg (by omega)]
  have hp : (2:ℚ)^16 ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
  have := width_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem lane_ok (k : Fin 3) (i : Fin 28) (r : ℕ) :
    fee1 (bucketLaw (i.val+1)) (Z k (i.val+1)) (Th Moment.width r) ≤ Load.unitCap k * lanes k i r := by
  unfold lanes
  split_ifs with h
  · refine (fee1_anti k _ le_rfl (Th_nonneg r)).trans ?_
    rw [fee1_eq]; exact T0_le k i
  · refine (fee1_anti k _ width_pos.le (width_le_Th (by omega))).trans ?_
    rw [fee1_eq]; exact Twidth_le k i

/-- The zero offers. -/
def zeroOffers : Uniform2754.ChainDetailed.Product.Offers := ⟨fun _ _ => 0, fun _ _ => []⟩

theorem zeroReceipt (q : ℕ) :
    Uniform2754.ChainDetailed.Product.Receipt q (fun _ _ _ => 0) zeroOffers (fun _ _ => 0) where
  nz := fun _ _ _ _ _ _ => le_rfl
  anti := fun _ _ _ _ _ _ => le_rfl
  wt := fun _ _ _ _ it hit => by simp [zeroOffers] at hit
  step := fun _ _ _ _ _ _ => by
    simp [Uniform2754.ChainDetailed.Product.StepHolds, Uniform2754.ChainDetailed.Product.stepSum,
      zeroOffers]
  last := fun _ _ _ _ => le_rfl

theorem zeroModel (q : ℕ) :
    Uniform2754.ChainDetailed.Product.Model q zeroOffers (fun _ _ => 0) (fun _ _ _ => 0) where
  term := fun _ _ _ _ => le_rfl
  recur := fun _ _ _ _ _ _ => by
    simp [Uniform2754.ChainDetailed.Product.stepSum, zeroOffers]

/-- **The scalar cell** (Columns §2), every field proved. -/
def scalarCell (k : Fin 3) (i : Fin 28) : CellDataC k i where
  ι := Unit
  C := Bucket (i.val+1)
  finι := inferInstance
  finC := inferInstance
  w := fun _ => 1
  ν := fun _ => bucketLaw (i.val+1)
  Z := fun _ => Z k (i.val+1)
  L := fun _ => lanes k i
  a := 1
  b := 0
  t16 := Moment.width
  hw0 := fun _ => zero_le_one
  hZ := fun _ c => Z_nonneg k _ c
  ha := zero_le_one
  hb := le_rfl
  hab := by norm_num
  ht := width_pos
  hwid := by ring
  hfeeAt := fun θ _ => by
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [fee1_eq]
  q := i.val+1
  V := fun _ _ _ => 0
  Cst := fun _ _ _ => 0
  O := zeroOffers
  G := fun _ _ => 0
  R := zeroReceipt _
  M := zeroModel _
  st := fun _ => False
  rs := fun _ => ⟨1, 0, 0, 0, 0⟩
  sc := fun _ => 0
  hroot := fun _ h => h.elim
  hsc := fun _ h => h.elim
  hL := fun _ h => h.elim
  rootCost := fun _ h => h.elim
  scalarLane := fun _ _ r _ => lane_ok k i r

theorem scalarCell_meanRoot (k : Fin 3) (i : Fin 28) : (scalarCell k i).meanRoot = mLit k i := by
  show ∑ _j : Unit, (1:ℚ) * lanes k i 0 = mLit k i
  rw [Fintype.sum_unique]; simp [lanes]

theorem scalarCell_feeRoot (k : Fin 3) (i : Fin 28) : (scalarCell k i).feeRoot = fLit k i := by
  show ∑ _j : Unit, (1:ℚ) * Phi 1 0 (lanes k i) 0 = fLit k i
  rw [Fintype.sum_unique]; simp [Phi, lanes]

#print axioms T0_le
#print axioms Twidth_le
#print axioms scalarCell
#print axioms scalarCell_meanRoot
#print axioms scalarCell_feeRoot
end
end Short2755.Primary.RootGame.Alias29.Reentry.ScalarCell
