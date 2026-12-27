import HT3LaunchBound2752
import HT3LaunchInsert2752

/-! Remove the first parent draw and insertion from the traversal
budget. Tail conditions still refer to the original loaded heap. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open LeafMark (Runs)
set_option autoImplicit false

/-- Resume at the first inserted parent record. The two earlier
calls are paid by the prefix, outside this budget. -/
def AfterInsert (sk : SecretKey) (h : Hash) (budget : Nat) :=
  ∀ s u, Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
      (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) s →
    FirstInsertion .keygen h s u →
    ∃ t i j k c, Runs .keygen h u t i j k ∧ Tail s t c ∧ k + c ≤ budget

theorem AfterInsert.middle {sk : SecretKey} {h : Hash} {budget : Nat}
    (run : AfterInsert sk h budget) : Middle sk h (2 + budget) := by
  intro s loaded
  obtain ⟨u,_,front,_,inserted⟩ := loaded.first_insert
  obtain ⟨t,i,j,k,c,path,out,price⟩ := run s u loaded inserted
  exact ⟨t,_,_,_,c,LeafAll.join front path,out,by omega⟩

theorem keygen_insert_blocks {sk : SecretKey} {h : Hash} {budget : Nat}
    (run : AfterInsert sk h budget) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
      (initialState images2752 .keygen sk))).compressions ≤ 380726 + budget := by
  simpa only [← Nat.add_assoc] using keygen_blocks run.middle fuel

#print axioms AfterInsert.middle
#print axioms keygen_insert_blocks
end Alias29.U2752.HT3.Launch
