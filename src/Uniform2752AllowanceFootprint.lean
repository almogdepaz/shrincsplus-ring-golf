import TopAllowanceBudget

/-!
# `Local.allowance_budget` with the table fixed to the tree's footprint

`Local.allowance_budget` takes a query set `D` that covers the footprint of the plan's tree and
an equivalence `split : (D → BitVec 256) × Pad ≃ Ω`. Taking `D` to be the footprint and `Ω` to be
`(D → BitVec 256) × Pad` itself, with `split` the identity, discharges both. The remaining inputs
are the draws `x`, the sample equivalence, `good`, and `usual`, `rare` and `cap`, all stated on
`Ω` directly. The statement holds for every `Top.Scan`.
-/
set_option autoImplicit false

namespace Alias29.U2752.Keygen
open ShrincsGolf Alias29.Contest OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.Top Uniform2752.Top.Allowance

/-- The answer space on the footprint of the plan's tree, with padding. -/
abbrev FootprintSpace (d : Plan (Node × Node)) (sk : SecretKey) (Pad : Type) :=
  (footprint (liftM (d.tree sk) : OracleComp World _) → BitVec 256) × Pad

/-- `Local.allowance_budget` with `D` the footprint and `split` the identity. -/
theorem Local.allowance_budget_footprint {Pad P : Type} [Fintype Pad] [Nonempty Pad]
    [Fintype P] [Nonempty P] {s : Submission} {b : Budget} {d : Plan (Node × Node)}
    {sk : SecretKey} (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (scan : Top.Scan) (model : d.tree sk = Top.root scan sk)
    (x : ∀ i : Site, Draw (FootprintSpace d sk Pad) i)
    (sample : FootprintSpace d sk Pad ≃ P × experiment.Ω) (good : FootprintSpace d sk Pad → Prop)
    (usual : ∀ ω, good ω → Top.scanBlocks scan sk (extend _ ∅ ω.1) ≤ 18 + reads (sample ω).2)
    (rare : ∀ ω, ¬ good ω → Exceptional x ω)
    (cap : ∀ ω, ¬ good ω → Top.scanBlocks scan sk (extend _ ∅ ω.1) ≤ 412 + 18 + twoPass) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER :=
  Local.allowance_budget path fits scan model _ (Finset.Subset.refl _) (Equiv.refl _) x sample
    good usual rare cap

#print axioms Local.allowance_budget_footprint
end Alias29.U2752.Keygen
