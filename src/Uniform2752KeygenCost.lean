import Uniform2752KeygenPath

/-!
`KeygenPath.keyEvidenceOfCost`: `KeygenPath.keyEvidence` with the moment condition (`cost`)
taken as an input, in place of the uniform block bound `B₁ + B₂ ≤ 395260`.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest (footprint)
open Keygen.RootPackets (Pair)
open scoped BigOperators

/-! ### The key evidence with the cost field as an input -/

/-- `keyEvidence` with the moment condition taken as given in place of the uniform block bound
`B₁ + B₂ ≤ 395260`. That bound is false for images2752: the reference model
(tools/check_keygen_image_2752.py) makes 395,523 one-block calls on the test key, 395,520 of them
in the tree. -/
noncomputable def keyEvidenceOfCost {m₁ B₁ X₁ m₂ B₂ X₂ rootAux : Nat}
    (fronts : SecretKey → OracleComp HashSpec MachineState)
    (run : ∀ sk, Front m₁ B₁ X₁ m₂ B₂ X₂ rootAux sk (fronts sk))
    (hm : m₁ + m₂ ≤ (budgetOf B₁ X₁ B₂ X₂ rootAux).treeLimit)
    (fits : (budgetOf B₁ X₁ B₂ X₂ rootAux).bound < CYCLE_LIMIT)
    (cost : ∀ sk, (𝔼 g : (footprint (liftM ((planOf fronts m₂ B₂ X₂ rootAux).tree sk) :
        OracleComp World _)) → BitVec 256,
      Alias29.Contest.blockRate BUDGET_KEYGEN ^ ShrincsGolfCandidate.S2795.Scheme.compBlocks
        (Alias29.Contest.extend (footprint (liftM ((planOf fronts m₂ B₂ X₂ rootAux).tree sk) :
          OracleComp World _)) ∅ g) ((planOf fronts m₂ B₂ X₂ rootAux).tree sk)) ≤
        Alias29.Contest.blockRate BUDGET_KEYGEN ^ 395260) :
    KeyEvidence images2752 Pair where
  plan := planOf fronts m₂ B₂ X₂ rootAux
  budget := budgetOf B₁ X₁ B₂ X₂ rootAux
  fits := fits
  path := fun sk => local_of_front (run sk) hm
  table := fun sk => footprint (liftM ((planOf fronts m₂ B₂ X₂ rootAux).tree sk) : OracleComp World _)
  covers := fun _ => Finset.Subset.refl _
  cost := cost

#print axioms keyEvidenceOfCost

end Alias29.U2752.KeygenPath
