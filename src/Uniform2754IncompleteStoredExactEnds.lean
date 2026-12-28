import Uniform2754IncompleteWavesClosed
import Uniform2754IncompleteStoredRow
import Uniform2754IncompleteD1Exact

/-! `Stored.Ends` by the exact end fold, and `Stored.Tables` for the D1 rows.

`endsExact R rho` stores the exact fold of the end stages from the guard seed, so its `checked`
field holds by `reachExact` with nothing evaluated.  Reading `top` at a cut 36 or 40 evaluates
that fold, so this instance is cheap only for cells whose routes avoid cuts 36 and 40; a stored
table for those cuts would replace it.  `Plan.tables` packages `wavesClosed`, `endsExact` and
`Terminal.gridMono` for `Plan.row`. -/

namespace Uniform2754.BlockFold

theorem reachExact {S α β : Type} [PartialOrder α] (K : β → Kernel S α) (bs : List β) (F : Vec S α) :
    Reach K bs F (foldVal K bs F) := by
  induction bs generalizing F with
  | nil => exact Vle_refl F
  | cons b bs ih => exact ⟨K b F, Vle_refl _, ih (K b F)⟩

end Uniform2754.BlockFold

namespace Uniform2754.IncompleteRows.Stored
open Finset BlockFold IncompleteLaw IncompleteEndFold
noncomputable section

def endsExact (R : Roots) (rho : ℕ → ℚ≥0) : Ends R rho where
  top b a e := foldVal kernel (stages R rho b a e) (guardSeed (billOf fee) (price R a e (44-b)))
  checked _ _ _ _ _ := reachExact kernel _ _

#print axioms endsExact
end
end Uniform2754.IncompleteRows.Stored

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
noncomputable section
namespace Stem.D1
namespace Plan

def tables {t q m : ℕ} (p : Plan t q m) (M : ℕ → ℚ≥0) : Stored.Tables (p.row M) where
  waves := Stored.wavesClosed
  ends := Stored.endsExact _ _
  mono := Terminal.gridMono

#print axioms tables
end Plan
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
