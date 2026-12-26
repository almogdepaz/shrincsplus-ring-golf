import Uniform2752AdjustedFee

/-!
# The linearity identity of the adjusted payment note

Equation (4) of `docs/reduction/Uniform2754WorkerThreeAdjusted.md` pointwise, and the
mean identity (5) `C_k = R_k − E 1[L = P = 1]` that follows from it.

With the fee (3) the trimmed integrand of
`Uniform2754TransportBottomDriverOuterMeterTrim.remaining` is

    r = 1[L = P = 0] * f (W (T,d)) − 1[L = P = 1],

where the first summand is `gain` and the second is the meter's own `excess`
(`excess_eq_overlap` reads `excess` as that flag). `actualSide_adjusted` averages this
over the tape, and `Family.actual_sub` averages over the table, the starts and the
answers in the order of `Family.actual`, which gives (5). `Family.actual_le` is the
inequality `C_k ≤ R_k`: the overlap mean is nonnegative.

Nothing here bounds `R_k`; that is open math and stays a hypothesis of the caller.
-/
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
attribute [local irreducible] frame opening

section Pointwise
variable {sz : Sizes}

theorem loss_cases (c : Common sz) (ss : Place → Spec sz) {n : ℕ} (d : Tape n) (b U : Table) :
    loss c ss d b U = 1 ∨ loss c ss d b U = 0 := by
  unfold loss Adaptive.loss
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem premium_cases (c : Common sz) (ss : Place → Spec sz) (Q : ℕ) (U : Table) (d : Tape (Q-2))
    (tag : Table → Tape (Q-2) → Prop) :
    premium c ss Q U d tag = 1 ∨ premium c ss Q U d tag = 0 := by
  unfold premium flag
  split
  · exact Or.inl rfl
  exact Or.inr rfl

/-- The subtrahend of (4): the meter's `excess` is the overlap flag `1[L = P = 1]`. -/
theorem excess_eq_overlap (c : Common sz) (ss : Place → Spec sz) (Q : ℕ) (U : Table)
    (d : Tape (Q-2)) (tag : Table → Tape (Q-2) → Prop) (b : Table) :
    excess c ss Q U d tag b = flag (loss c ss d b U = 1 ∧ premium c ss Q U d tag = 1) := by
  unfold excess flag
  rcases loss_cases c ss d b U with hl|hl <;>
    rcases premium_cases c ss Q U d tag with hp|hp <;> rw [hl,hp]
  · rw [if_pos (⟨rfl,rfl⟩ : (1:ℚ) = 1 ∧ (1:ℚ) = 1),show (1:ℚ)+1-1 = 1 by ring]
    exact max_eq_right zero_le_one
  · rw [if_neg (fun hc => absurd hc.2 zero_ne_one),show (1:ℚ)+0-1 = 0 by ring]
    exact max_self 0
  · rw [if_neg (fun hc => absurd hc.1 zero_ne_one),show (0:ℚ)+1-1 = 0 by ring]
    exact max_self 0
  · rw [if_neg (fun hc => absurd hc.1 zero_ne_one),show (0:ℚ)+0-1 = -1 by ring]
    exact max_eq_left (by norm_num : (-1:ℚ) ≤ 0)
#print axioms excess_eq_overlap

/-- The arithmetic of (4): charging one on the trimmed rows cancels against the
first maximum of `remaining`, and leaves the fee itself on the rows that stay. -/
theorem trim_split {p : Prop} [Decidable p] (y e : ℚ) (nn : 0 ≤ y) :
    (if p then (0:ℚ) else max 0 (if p then 1 else y)) - e = (if p then (0:ℚ) else y) - e := by
  by_cases hp : p
  · rw [if_pos hp,if_pos hp]
  rw [if_neg hp,if_neg hp,if_neg hp,max_eq_right nn]
end Pointwise

namespace Dispatch
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
    (sk : SecretKey) (oracle : Table → Hash) (keep : Table → Prop)

/-- Event (1) of the note at the network `v`: a kept win of the moved table on a
source with no guessing row, no tag and an alive run. -/
def gainOn (v : Network) (T : Table) (d : Tape (Q-2)) : ℚ :=
  if 1 ≤ x.charged g r h v T d then 0 else x.moved g r h sk oracle keep v T d

def gain (T : Table) (d : Tape (Q-2)) : ℚ :=
  x.gainOn g r h sk oracle keep (x.applyAt T) T d

theorem gainOn_nn (v : Network) (T : Table) (d : Tape (Q-2)) :
    0 ≤ x.gainOn g r h sk oracle keep v T d := by
  unfold gainOn
  split
  · exact le_rfl
  exact flag_nn _

/-- (4): the trimmed integrand of the fee (3). `remaining` reads the fee only at `T` and `d`,
so the fee stays a variable here and only its value there is fixed; that keeps the meter's
own fee function out of the unification. -/
theorem remaining_adjusted (v : Network) (T : Table) (d : Tape (Q-2))
    (fee : Table → Tape (Q-2) → ℚ)
    (hfee : fee T d = max 0 (x.feeOn g r h sk oracle keep v T d)) :
    remaining (v.observed Q g r h) (v.cells g r h) Q T d fee (x.tag g r h) Network.baseTable =
      x.gainOn g r h sk oracle keep v T d -
        excess (v.observed Q g r h) (v.cells g r h) Q T d (x.tag g r h) Network.baseTable := by
  unfold remaining
  rw [hfee]
  unfold gainOn feeOn charged
  exact trim_split _ _ (flag_nn _)
#print axioms remaining_adjusted

/-- The mean of event (1) over the tape: the note's R contribution at one table. -/
def gainMean (T : Table) : ℚ := (fair (Q-2)).ev (x.gain g r h sk oracle keep T)

/-- The mean of the overlap flag over the tape: the note's `E 1[L = P = 1]` at one table. -/
def overlapMean (T : Table) : ℚ :=
  (fair (Q-2)).ev (fun d => excess ((x.applyAt T).observed Q g r h) ((x.applyAt T).cells g r h)
    Q T d (x.tag g r h) Network.baseTable)

theorem overlapMean_nn (T : Table) : 0 ≤ x.overlapMean g r h T :=
  mean_nn _ _ (fun _ => le_max_left _ _)

theorem gainMean_nn (T : Table) : 0 ≤ x.gainMean g r h sk oracle keep T :=
  mean_nn _ _ (fun d => x.gainOn_nn g r h sk oracle keep _ T d)
end Dispatch

namespace Trial
variable {Q : ℕ} {xs : Dispatch Q} {g : DigGame} {r : Starts} {h : DigTab}
    (t : Trial Q xs.applyAt g r h) (sk : SecretKey) (oracle : Table → Hash) (keep : Table → Prop)

set_option maxRecDepth 16000 in
/-- (4) averaged over the tape, inside the `actualSide` of the note's record. -/
theorem actualSide_adjusted (hf : t.fee = xs.adjustedFee g r h sk oracle keep)
    (ht : t.tag = xs.tag g r h) (T : Table) :
    t.actualSide T = xs.gainMean g r h sk oracle keep T - xs.overlapMean g r h T := by
  unfold actualSide adjusted net
  rw [hf,ht]
  refine Eq.trans (congrArg (Law.ev (fair (Q-2))) (funext fun d => ?_)) (RootGame.sub _ _ _)
  exact xs.remaining_adjusted g r h sk oracle keep (xs.applyAt T) T d
    (fun U e => max 0 (xs.adjustedFee g r h sk oracle keep U e)) rfl
#print axioms actualSide_adjusted
end Trial

namespace Dispatch
variable {Q : ℕ} (x : Dispatch Q) (g : DigGame) (r : Starts) (h : DigTab)
    (sk : SecretKey) (oracle : Table → Hash) (keep : Table → Prop)

/-- (4) averaged over the tape, for the record built in `adjustedRetained`. -/
theorem keptRecord_actualSide
    (valid : ∀ U, x.wins sk oracle U ∧ keep U → (x.applyAt U).Valid sk oracle U) (T : Table) :
    (x.trial g r h (x.keptRecord g r h (x.adjustedRetained g r h sk oracle keep valid))).actualSide T
      = x.gainMean g r h sk oracle keep T - x.overlapMean g r h T :=
  Trial.actualSide_adjusted _ sk oracle keep rfl rfl T
#print axioms keptRecord_actualSide
end Dispatch

namespace Family
variable {E : Type} [Fintype E] {Q : ℕ} (a : Family E Q) (ξ : Law E)

/-- The three integrations of `Family.actual` are linear, in that order. -/
theorem actual_sub (p q : InputAt E → Table → ℚ)
    (split : ∀ i U, (a.trial i.1 i.2.1 i.2.2).actualSide U = p i U - q i U) :
    a.actual ξ =
      mean ξ a.audit.supply a.audit.emit p - mean ξ a.audit.supply a.audit.emit q := by
  have inner : ∀ i : InputAt E, (counting Table).ev (a.trial i.1 i.2.1 i.2.2).actualSide =
      (counting Table).ev (p i) - (counting Table).ev (q i) := fun i =>
    Eq.trans (congrArg (Law.ev (counting Table)) (funext (split i)))
      (RootGame.sub (counting Table) (p i) (q i))
  exact Eq.trans
    (congrArg (Law.ev (inputs ξ a.audit.supply a.audit.emit)) (funext inner))
    (RootGame.sub _ _ _)

theorem mean_nonneg (q : InputAt E → Table → ℚ) (nn : ∀ i U, 0 ≤ q i U) :
    0 ≤ mean ξ a.audit.supply a.audit.emit q := by
  unfold mean
  exact mean_nn _ _ (fun i => mean_nn _ _ (nn i))

/-- (5): dropping the overlap mean is a valid upper bound, and only that. -/
theorem actual_le (p q : InputAt E → Table → ℚ)
    (split : ∀ i U, (a.trial i.1 i.2.1 i.2.2).actualSide U = p i U - q i U)
    (nn : ∀ i U, 0 ≤ q i U) :
    a.actual ξ ≤ mean ξ a.audit.supply a.audit.emit p := by
  rw [a.actual_sub ξ p q split]
  exact sub_le_self _ (a.mean_nonneg ξ q nn)
#print axioms actual_sub
#print axioms actual_le
end Family
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
