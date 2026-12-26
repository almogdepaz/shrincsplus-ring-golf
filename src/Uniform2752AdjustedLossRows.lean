import Uniform2754TransportBottomDriverOuterServiceHits
import Uniform2754TransportBottomDriverOuterServicePrice

/-!
# §1 of the adjusted payment note: the loss flag as a test on the rows of the source

`docs/reduction/Uniform2754WorkerThreeAdjusted.md`, §1:

    L = 1  iff  ∃ p, T ∈ bits c ss p and 1 ≤ (row c ss T d p).guesses d T.

The note's derivation: put `r₀ = fun _ => T` in `Adaptive.Contains`, whose two tests then read
`r₀ p = T` and `Adaptive.frozen (family c ss d) B p r₀`; the landed `freeze` rewrites that frozen
configuration to `family c ss d p r₀`, which is `row c ss T d p` by definition.

This is the reading of L that §5 uses, where L = 0 on a source has to say that no active row there
has guesses one or more. Nothing here is new mathematics: `freeze` carries it.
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (d : Tape n) (b : Table)
    (T : Table)

/-- §1: at the constant assignment, the test inside `Adaptive.Contains` is a test on the row of
`T` at `p`. -/
theorem contains_row (p : Place) :
    Adaptive.Contains (bits c ss) (family c ss d) b d p (fun _ => T) ↔
      T ∈ bits c ss p ∧ 1 ≤ (row c ss T d p).guesses d T := by
  unfold Adaptive.Contains
  rw [freeze c ss d p (fun _ => T) b]
  exact Iff.rfl

/-- §1: the loss flag of a source reads off its own rows. -/
theorem loss_eq_rows :
    loss c ss d b T =
      if ∃ p, T ∈ bits c ss p ∧ 1 ≤ (row c ss T d p).guesses d T then 1 else 0 := by
  unfold loss Adaptive.loss
  simp only [contains_row c ss d b T]

theorem loss_eq_one_iff :
    loss c ss d b T = 1 ↔ ∃ p, T ∈ bits c ss p ∧ 1 ≤ (row c ss T d p).guesses d T := by
  rw [loss_eq_rows]
  constructor
  · intro hl
    by_contra hc
    rw [if_neg hc] at hl
    exact absurd hl (by norm_num)
  intro hp
  rw [if_pos hp]
#print axioms contains_row
#print axioms loss_eq_rows
#print axioms loss_eq_one_iff
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
