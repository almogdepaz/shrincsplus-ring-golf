import FoldRoundCode
import ShrincsGolf.Statements

/-!
# Folded-chain dominance (A38 M9, part 1b)

Statement.

* `runFoldChain H p aux s k x` runs `k` steps of an absorbing chain with address `p` from step
  `s` and node `x`: step `t` hashes `p.query t x (aux t)` under `H` and reduces the answer with
  `FoldRound.result`. `aux t` is the pair of earlier endpoints read at step `t`.
* `iter f s k x` iterates a step function `f t` from step `s`; `iter_add` splits a run and
  `iter_dominance` is the dominance for any two step functions. `runFoldChain` is `iter` of
  the folded step.
* `runFoldChain_add`: `m + k` steps from `s` are `m` steps, then `k` steps from `s + m`.
* `fold_chain_dominance`: let a verifier's chain (pairs `aux_v`) start at step `st★ < st` from
  `x_ver`, and reach after `(st - st★) + k` steps the node that the signer's chain (pairs
  `aux_s`) reaches after `k` steps from `x_sig` at step `st`. Then either the verifier's node at
  step `st` is already `x_sig`, or at some round `d < k` the two chains make different
  queries at step `st + d` (different node or different pair) whose reduced answers agree.

No probability is stated here; the rate of either event is charged elsewhere. What is tied to
the image: the query is `FoldRound.Address.query` and the reduction `FoldRound.result` (main).
-/

namespace Alias29.U2752.SecurityCombinatorics
open ShrincsGolf
set_option autoImplicit false

/-- `k` steps of a step function from step `s`. -/
def iter (f : Nat → FoldRound.Node → FoldRound.Node) : Nat → Nat → FoldRound.Node → FoldRound.Node
  | _, 0, x => x
  | s, k + 1, x => iter f (s + 1) k (f s x)

theorem iter_add (f : Nat → FoldRound.Node → FoldRound.Node) :
    ∀ (m k s : Nat) (x : FoldRound.Node), iter f s (m + k) x = iter f (s + m) k (iter f s m x)
  | 0, k, s, x => by rw [Nat.zero_add, Nat.add_zero]; rfl
  | m + 1, k, s, x => by
    rw [show m + 1 + k = (m + k) + 1 by omega]
    show iter f (s + 1) (m + k) (f s x) = iter f (s + (m + 1)) k (iter f (s + 1) m (f s x))
    rw [iter_add f m k (s + 1), show s + 1 + m = s + (m + 1) by omega]

/-- Two chains that end equal but start different first agree after different inputs. -/
theorem iter_dominance (fv fs : Nat → FoldRound.Node → FoldRound.Node) :
    ∀ (k st : Nat) (xv xs : FoldRound.Node), iter fv st k xv = iter fs st k xs → xv ≠ xs →
      ∃ d < k, iter fv st d xv ≠ iter fs st d xs ∧
        fv (st + d) (iter fv st d xv) = fs (st + d) (iter fs st d xs)
  | 0, _, _, _, e, ne => absurd e ne
  | k + 1, st, xv, xs, e, ne => by
    by_cases h1 : fv st xv = fs st xs
    · exact ⟨0, Nat.zero_lt_succ k, ne, h1⟩
    · obtain ⟨d, hd, hne, hcol⟩ := iter_dominance fv fs k (st + 1) _ _ e h1
      refine ⟨d + 1, Nat.succ_lt_succ hd, ?_, ?_⟩
      · show iter fv (st + 1) d (fv st xv) ≠ iter fs (st + 1) d (fs st xs)
        exact hne
      · show fv (st + (d + 1)) (iter fv (st + 1) d (fv st xv)) =
          fs (st + (d + 1)) (iter fs (st + 1) d (fs st xs))
        rw [show st + (d + 1) = st + 1 + d by omega]
        exact hcol

/-- `k` steps of a folded chain from step `s`. -/
def runFoldChain (H : Hash) (p : FoldRound.Address) (aux : Nat → FoldRound.Pair) :
    Nat → Nat → FoldRound.Node → FoldRound.Node :=
  iter fun t x => FoldRound.result (H (p.query t x (aux t)))

theorem runFoldChain_add (H : Hash) (p : FoldRound.Address) (aux : Nat → FoldRound.Pair)
    (m k s : Nat) (x : FoldRound.Node) :
    runFoldChain H p aux s (m + k) x =
      runFoldChain H p aux (s + m) k (runFoldChain H p aux s m x) :=
  iter_add _ m k s x

theorem fold_chain_dominance (H : Hash) (p : FoldRound.Address)
    (aux_v aux_s : Nat → FoldRound.Pair) {st_star st k : Nat} (hlt : st_star < st)
    (x_ver x_sig : FoldRound.Node)
    (hterm : runFoldChain H p aux_v st_star ((st - st_star) + k) x_ver =
      runFoldChain H p aux_s st k x_sig) :
    runFoldChain H p aux_v st_star (st - st_star) x_ver = x_sig ∨
      ∃ d < k,
        (runFoldChain H p aux_v st d (runFoldChain H p aux_v st_star (st - st_star) x_ver),
            aux_v (st + d)) ≠
          (runFoldChain H p aux_s st d x_sig, aux_s (st + d)) ∧
        FoldRound.result (H (p.query (st + d)
            (runFoldChain H p aux_v st d (runFoldChain H p aux_v st_star (st - st_star) x_ver))
            (aux_v (st + d)))) =
          FoldRound.result (H (p.query (st + d) (runFoldChain H p aux_s st d x_sig)
            (aux_s (st + d)))) := by
  rw [runFoldChain_add, Nat.add_sub_of_le hlt.le] at hterm
  by_cases h0 : runFoldChain H p aux_v st_star (st - st_star) x_ver = x_sig
  · exact Or.inl h0
  · right
    obtain ⟨d, hd, hne, hcol⟩ := iter_dominance _ _ k st _ _ hterm h0
    exact ⟨d, hd, fun e => hne (congrArg Prod.fst e), hcol⟩

#print axioms iter_add
#print axioms iter_dominance
#print axioms runFoldChain_add
#print axioms fold_chain_dominance
end Alias29.U2752.SecurityCombinatorics
