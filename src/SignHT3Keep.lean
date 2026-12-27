import SignHT3SavedRoot

/-! Match the selected row at HT2 entry to the original HT3 mark
stores. The reveal digits can arrive later, after the HT2 search. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {h : Hash} {s u v entry tree : MachineState} {n k c b : Nat}

namespace Retained

/-- Extend every witness by the actual instruction count of a
bank-preserving suffix. No additional mark stores are required. -/
theorem Kept.append (kept : Kept u v) (marks : Range h s u 0 389340 n)
    (run : LeafMark.Runs .sign h u v k c b) : Range h s v 0 389340 (n+k) := by
  exact marks.trans ⟨le_rfl, le_rfl, ⟨c, b, run⟩, kept, fun _ _ _ _ _ _ _ _ => by omega⟩

/-- A later search only needs to preserve the 22 addresses eventually
read. Their step numbers need not be known at the earlier boundary. -/
theorem Kept.for_reveal (kept : Kept u v) (suffix : SelectionsKept v entry)
    (bound : selectedLeaf entry < 412) : SelectionsKept u entry := by
  intro i hi
  refine (suffix i hi).trans (kept _ ?_)
  rw [offset_eq]
  exact LeafMark.index_lt bound hi (Nat.sub_le _ _)

end Retained

open Retained (Kept Range Visit all_marks selectedLeaf SelectionsKept)
namespace Signer.Scan.HT3.Opening

variable {S : OpenScan} {t : Top2752 S.toScan} {p : Place}
  {fs : Uniform2752.Loop.History Place} {z : MachineState} {l d : Nat}

/-- The admitted coordinates, the actual HT2 tree argument and the
row used by the later mark selector all name the same opened leaf. -/
theorem Admitted.row (done : Admitted z tree v S t h l d fs p) :
    ∃ a o, AtHT2 a v S t p o ∧ v.getReg .x11 = v.getMem 0x1100 ∧
      selectedLeaf v = o.index ∧ o.index < 412 := by
  obtain ⟨old, tape, scan, a, o, hit, at2, _⟩ := done
  have eq : v.getMem 0x1100 = word o.index := by
    rw [at2.out.frame _ (by exact ⟨.inl (by decide), by decide⟩), at2.opened.index]
    exact hit.coords.row
  have bound : o.index < 412 := at2.opened.index.symm ▸ p.2.2.2.isLt
  refine ⟨a, o, at2, at2.tree.trans eq.symm, ?_, bound⟩
  rw [selectedLeaf, eq, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Use the execution and bank equality from `Roots.from_root_kept`.
The prefix supplies the retained range up to root entry. Every step
of every chain on the selected leaf is still readable at HT2 entry. -/
theorem Admitted.marks (done : Admitted z tree v S t h l d fs p)
    (marks : Range h s u 0 389340 n) (kept : Kept u v)
    (run : LeafMark.Runs .sign h u v k c b) :
    ∃ a o, AtHT2 a v S t p o ∧ v.getReg .x11 = v.getMem 0x1100 ∧
      selectedLeaf v = o.index ∧
      ∀ i < 22, ∀ j ≤ LeafMark.last i, ∃ w, Visit h s v (n+k) o.index i j w ∧
        Alias29.U2752.Retained.read v (LeafMark.index o.index i j) = Alias29.U2752.Retained.live w := by
  obtain ⟨a, o, at2, arg, row, bound⟩ := done.row
  exact ⟨a, o, at2, arg, row, fun _ hi _ hj => all_marks (kept.append marks run) bound hi hj⟩

/-- For the reveal call it suffices to retain the row and its selected
slots across the intervening HT2 search. -/
theorem Admitted.for_reveal (done : Admitted z tree v S t h l d fs p)
    (kept : Kept u v) (row : entry.getMem 0x1100 = v.getMem 0x1100)
    (suffix : SelectionsKept v entry) :
    ∃ a o, AtHT2 a v S t p o ∧ selectedLeaf entry = o.index ∧
      selectedLeaf entry < 412 ∧ SelectionsKept u entry := by
  obtain ⟨a, o, at2, _, eq, bound⟩ := done.row
  have leaf : selectedLeaf entry = o.index := (congrArg BitVec.toNat row).trans eq
  have lt : selectedLeaf entry < 412 := leaf.symm ▸ bound
  exact ⟨a, o, at2, leaf, lt, kept.for_reveal suffix lt⟩

#print axioms Kept.append
#print axioms Admitted.row
#print axioms Admitted.marks
#print axioms Admitted.for_reveal
end Signer.Scan.HT3.Opening
end Alias29.U2752
