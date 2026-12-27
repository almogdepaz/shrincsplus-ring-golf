import HT3MarksLeaf

/-! At leaf dispatch the last three ideal endpoints are copied to
the leaf triple array. All 945 split records survive the copy. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {f g j X : Nat} {h : Hash} {lf : Top.Leaf}

def Triple (s : MachineState) (f : Nat) (xs : Node × Node × Node) :=
  NodeAt s (triples f) xs.1 ∧
  NodeAt s (triples f + 24) xs.2.1 ∧
  NodeAt s (triples f + 48) xs.2.2

theorem exported (out : Exported s t f) (ends : Ends s 22 (Top.endpoints lf)) :
    Triple t f (Top.triple lf) := by
  have node (i : Nat) (hi : i < 3) :
      NodeAt t (triples f + BitVec.ofNat 64 (8*(3*i))) ((Top.endpoints lf).getD (19+i) 0) := by
    obtain ⟨lo,mid,high⟩ := ends.get (19+i) (by omega)
    refine ⟨(out.words _ (by omega)).trans ?_,?_,?_⟩
    · interval_cases i <;> exact lo
    · rw [BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 (8*1) from rfl,
        ← BitVec.ofNat_add,← Nat.mul_add,out.words _ (by omega)]
      interval_cases i <;> exact mid
    · rw [BitVec.add_assoc,show 16#64 = BitVec.ofNat 64 (8*2) from rfl,
        ← BitVec.ofNat_add,← Nat.mul_add,out.words _ (by omega)]
      interval_cases i <;> exact high
  have first := node 0 (by decide)
  rw [show BitVec.ofNat 64 (8*(3*0)) = 0#64 from rfl,BitVec.add_zero] at first
  exact ⟨first,node 1 (by decide),node 2 (by decide)⟩

theorem export_kept (out : Exported s t f) (hf : f < 412) : Retained.Kept s t := by
  apply Retained.Kept.of_frame
  intro p hp
  have far := hp.1
  apply out.frame
  intro i hi
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms exported
#print axioms export_kept
end Alias29.U2752.Signer.HT3Marks
