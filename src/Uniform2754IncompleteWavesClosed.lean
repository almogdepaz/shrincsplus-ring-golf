import Uniform2754IncompleteStored
import Uniform2754IncompleteClosed29

/-! The stored wave arrays of `IncompleteRows.Stored.Waves`, from the closed
entry bounds `entry28_closed` and `entry32_closed`: `wavesClosed.data b i j`
is `E28 i j / 2^120` at cut 28 and `E32 i j / 2^120` at cut 32. With it,
`Stored.nodeBound` bounds `wave` at the early cuts by a 30 x 30 sum of
`waveWeight` times literals, without the block folds. -/
namespace Uniform2754.IncompleteRows.Stored
open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteWordEval IncompleteTopEval IncompleteLaw
noncomputable section

def closedData (b i j : ℕ) : ℚ≥0 :=
  if b = 28 then (look IncompleteEntry28Data.E28 i j : ℚ≥0) / 2^120
  else (look IncompleteEntry32Data.E32 i j : ℚ≥0) / 2^120

theorem blocks32 : blocks 32 = block32 29 (groups IncompleteCap.cap 32 28 29) := by
  unfold blocks; rw [if_neg (by decide)]

theorem blocks28 : blocks 28 = block28 29 (groups IncompleteCap.cap 28 28 29) := by
  unfold blocks; rw [if_pos rfl]

def wavesClosed : Waves where
  data := closedData
  checked := by
    intro b hb w
    rcases hb with rfl | rfl
    · simp only [closedData]
      exact IncompleteClosed29.entry28_closed blocks blocks32 blocks28 w
    · have h : ¬ ((32:ℕ) = 28) := by decide
      simp only [closedData, if_neg h]
      exact IncompleteClosed29.entry32_closed blocks blocks32 w

#print axioms wavesClosed
end
end Uniform2754.IncompleteRows.Stored
