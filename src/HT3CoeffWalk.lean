import HT3CoeffGroups

/-! The ideal leaf computed from the answers to group f/12 is
precisely entry f of the cached leaf list. -/

namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (digits limbs prologue)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open Alias29.Images.Tree (seed128)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 open3_index)

variable {i n f : Nat} {sk : SecretKey} {h : Hash} {co : List Nat}

def coefs (h : Hash) (sk : SecretKey) (g : Nat) :=
  coefsOf (digits g) (number h (seed128 sk) g)

private theorem refresh (prev : i % 12 ≠ 0 → co = coefs h sk (i/12)) :
    evalWithAnswerFn h (Top.refresh sk i co) = coefs h sk (i/12) := by
  unfold Top.refresh
  split
  · exact ideal _ _ _
  · rename_i notFirst
    exact prev notFirst

private theorem walk (lo : i ≤ f) (hi : f < i+n)
    (prev : i % 12 ≠ 0 → co = coefs h sk (i/12)) :
    (evalWithAnswerFn h (Top.walk sk n i co)).getD (f-i) [] = idealLeaf h (seed128 sk) f := by
  induction n generalizing i co with
  | zero => omega
  | succ n ih =>
    rw [Top.walk,evalWithAnswerFn_bind,refresh prev,evalWithAnswerFn_bind,
      evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst f
      rw [Nat.sub_self,List.getD_cons_zero]
      rfl
    · rw [show f-i = f-(i+1)+1 by omega,List.getD_cons_succ]
      apply ih lt (by omega)
      intro next
      rw [show (i+1)/12 = i/12 by omega]

theorem leaf_eq (h : Hash) (sk : SecretKey) (hf : f < 412) :
    (evalWithAnswerFn h (Top.leaves sk)).getD f [] = idealLeaf h (seed128 sk) f :=
  walk (i := 0) (n := 412) (co := []) (Nat.zero_le f) hf (by simp)

theorem opened_eq {S : OpenScan} {a : Top.Top2752 S.toScan}
    {p : Uniform2752.Digest.Place} {o : Opened}
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) :
    o.leaf = idealLeaf h (seed128 sk) o.index := by
  obtain ⟨eq,lt,leaf⟩ := open3_index _ _ _ opened
  rw [leaf,← eq,(Top.cached_leaves S.toScan sk h cache).1]
  exact leaf_eq _ _ lt

#print axioms leaf_eq
#print axioms opened_eq
end Alias29.U2752.Signer.HT3Coeff
