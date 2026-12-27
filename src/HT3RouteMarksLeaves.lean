import HT3RouteMarksState

/-! Preserve the order of the ideal scan input and expose any
subsequently chosen opening to the zero-HASH reveal. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {sk : SecretKey} {s u z : MachineState}
  {k n f : Nat}
  {S : Uniform2752.Visit.HT3.OpenScan} {a : Top.Top2752 S.toScan}
  {p : Uniform2752.Digest.Place} {o : Uniform2752.Visit.HT3.Opened}

open Uniform2752.Visit.HT3 (open3 open3_index)

private theorem outputTriple {ls : List Top.Leaf} (lt : f < ls.length)
    (out : HT3Coeff.Output s f (ls.getD f [])) :
    HT3Marks.Triple s f ((Top.triples ls).getD f (0,0,0)) := by
  have triple := out.triple
  rw [List.getD_eq_getElem _ _ lt] at triple
  rw [Top.triples, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt),
    List.getElem_map]
  exact triple

theorem LeafValues.triples (a : LeafValues sk h s) (hf : f < 412) :
    HT3Marks.Triple s f
      ((Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD f (0,0,0)) := by
  have lt : f < (evalWithAnswerFn h (Top.leaves sk)).length := by
    rw [(Top.leaves_shape h sk).1]
    exact hf
  exact outputTriple lt (a.outputs f hf)

theorem LeafValues.opened (values : LeafValues sk h s)
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) : HT3Coeff.Output s o.index o.leaf := by
  have hf := (open3_index _ _ _ opened).2.1
  have out := values.outputs o.index hf
  rw [HT3Coeff.leaf_eq _ _ hf] at out
  rw [HT3Coeff.opened_eq cache opened]
  exact out

/-- The remaining traversal and signer search need only preserve the
22 slots read by the actual reveal and establish its entry conditions. -/
theorem LeafValues.disclose (values : LeafValues sk h s) (marks : Retained.Range h z s 0 389340 n)
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) (ready : HT3Disclose.Ready u o k)
    (kept : Retained.SelectionsKept s u) :
    ∃ v, HT3Disclose.Run u v o.leaf (HT3Disclose.digits k) ∧
      Retained.Revealed h z s n u v := by
  have entry := ready.entry opened
  have d := HT3Disclose.Decoded.of_output ready.output ready.rank
  have shape := HT3Disclose.Shape.cached cache opened
  have bank := (values.opened cache opened).bank
  rw [← ready.index] at bank
  have src := bank.selected kept d
  obtain ⟨v,run⟩ := HT3Disclose.run entry d shape src
  exact ⟨v,run,run.revealed d shape src marks kept entry.bound⟩

#print axioms LeafValues.triples
#print axioms LeafValues.opened
#print axioms LeafValues.disclose
end Alias29.U2752.HT3.Launch
