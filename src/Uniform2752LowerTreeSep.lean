import Uniform2752KeyTreeLayer
import Alias29TreeLeafRun

/-!
# Lower-tree programs make no key-tree query (visit side of referee obligation (b))

`Uniform2752KeyTreeLayer.feet_miss_key` reduces obligation (b) of the mark conditioning to a
named input on the visit: no query of the visit is a `KeyWord` (tag below 2, layer nibble 3).
This module proves that input for the parametric lower-tree programs the visit calls on layers
`l < 16`, `l ≠ 3` (HT2, HT1, HT0 are `l = 2, 1, 0`):

* `qall_htChainM`, `qall_foldChainM`: the chain and absorbing-chain walks (`Alias29TreeFold`).
* `qall_coefsM_low`: the coefficient requests (`wirePrfHt l`, `Alias29TreeCoef`).
* `qall_leafFinM`: the leaf hash's second call on a doubled layer (`wireLeaf2`, `Alias29TreeDouble`).
* `qall_htLeafM`: a whole leaf (`Alias29TreeLeafRun.htLeafM`), and its leaf hash `wireFoldLeaf`.
* `notKey_wireRep`: `wireRep` queries at such a layer.

All are statements about query encodings only: the layer field of word 0 is `l % 16 = l ≠ 3`
(`layerOf_wireCircuit`, `layerOf_wirePrf`, `layerOf_wireRep`). No hypotheses beyond `l < 16`,
`l ≠ 3`, which hold for `l = 0, 1, 2`.
The lower-layer offer scans (shared search, held) are not covered.
-/

namespace Uniform2752.KeyTreeSep
open ShrincsGolf OracleComp
open Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word mkQuery)
open Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 8000

/-- Not a key-tree query. -/
def NotKey (q : Query) : Prop := ¬ KeyWord q

theorem layerOf_wireRep (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) :
    layerOf (wireRep kind layer word1 idx1 idx2 j x) = layer % 16 := by
  unfold layerOf wireRep
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  simp only [if_true, packHdr0, TAG_CIRCUIT]
  rw [BitVec.toNat_ofNat]
  omega

theorem qall_seqM_notKey {α : Type} (f : Nat → OracleComp HashSpec α)
    (hf : ∀ i, QAll NotKey (f i)) : ∀ n i, QAll NotKey (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

section
variable {l : Nat} (hl : l < 16) (h3 : l ≠ 3)
include hl h3

theorem notKey_circuit (kind word1 idx1 idx2 step : Nat) (nodes : List Node) :
    NotKey (wireCircuit 1 (by decide) kind l word1 idx1 idx2 step nodes) :=
  not_keyWord_wireCircuit _ _ _ _ _ _ _ hl h3

theorem notKey_wireRep (kind word1 idx1 idx2 j : Nat) (x : BitVec 256) :
    NotKey (wireRep kind l word1 idx1 idx2 j x) := by
  rintro ⟨_, e⟩
  rw [layerOf_wireRep, Nat.mod_eq_of_lt hl] at e
  exact h3 e

theorem qall_htChainM (tree lf ch : Nat) : ∀ n st nd, QAll NotKey (htChainM l tree lf ch st n nd) := by
  intro n
  induction n with
  | zero => intro st nd; exact qall_pure _ _
  | succ n ih =>
    intro st nd
    exact qall_query _ _ _ (notKey_circuit hl h3 _ _ _ _ _ _) fun _ => ih _ _

theorem qall_foldChainM (tree lf c : Nat) (es : List Node) :
    ∀ n st x, QAll NotKey (foldChainM l tree lf c es st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact qall_pure _ _
  | succ n ih =>
    intro st x
    exact qall_query _ _ _ (notKey_circuit hl h3 _ _ _ _ _ _) fun _ => ih _ _

theorem qall_coefsM_low (seed : BitVec 128) (tree g : Nat) : QAll NotKey (coefsM seed l tree g) :=
  qall_bind _ _ _ (qall_seqM_notKey _ (fun _ => qall_query _ _ _
    (not_keyWord_wirePrf _ _ _ _ _ _ hl h3) fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

theorem qall_leafFinM (tree lf : Nat) (ans : BitVec 256) : QAll NotKey (leafFinM l tree lf ans) := by
  unfold leafFinM
  cases DBL l
  · exact qall_pure _ _
  · exact qall_query _ _ _ (notKey_wireRep hl h3 _ _ _ _ _ _) fun _ => qall_pure _ _

theorem qall_htLeafM (tree lf : Nat) (coefs ds : List Nat) :
    QAll NotKey (htLeafM l tree lf coefs ds) := by
  unfold htLeafM
  refine qall_bind _ _ _ (qall_seqM_notKey _ (fun c =>
    qall_bind _ _ _ (qall_htChainM hl h3 _ _ _ _ _ _) fun _ =>
      qall_bind _ _ _ (qall_htChainM hl h3 _ _ _ _ _ _) fun _ => qall_pure _ _) _ _) fun _ => ?_
  refine qall_bind _ _ _ (qall_seqM_notKey _ (fun c =>
    qall_bind _ _ _ (qall_foldChainM hl h3 _ _ _ _ _ _ _) fun _ =>
      qall_bind _ _ _ (qall_foldChainM hl h3 _ _ _ _ _ _ _) fun _ => qall_pure _ _) _ _) fun _ => ?_
  exact qall_query _ _ _ (notKey_circuit hl h3 _ _ _ _ _ _) fun _ =>
    qall_bind _ _ _ (qall_leafFinM hl h3 _ _ _) fun _ => qall_pure _ _

end

/-- The three lower layers satisfy the side conditions. -/
theorem low_layers (l : Nat) (hl : l < 3) : l < 16 ∧ l ≠ 3 := by omega

#print axioms layerOf_wireRep
#print axioms notKey_wireRep
#print axioms qall_htChainM
#print axioms qall_foldChainM
#print axioms qall_coefsM_low
#print axioms qall_leafFinM
#print axioms qall_htLeafM
#print axioms low_layers
end Uniform2752.KeyTreeSep
