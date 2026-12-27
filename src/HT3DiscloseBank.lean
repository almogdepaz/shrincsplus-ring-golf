import HT3DiscloseDigits

/-! The split SD/SD/SW layout of the retained HT3 marks. The trace
condition concerns the values live before each mark store. -/

namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node nodeLo0 nodeLo1 nodeHiBit NodeRegs)
open Alias29.U2752.Top (Leaf width)
open Uniform2752.Visit.HT3 (disclose3)
open Scan
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {s t u v : MachineState} {h : Hash} {i j f n : Nat} {lf : Leaf}
  {ds : List Nat} {x : Node}

def record (x : Node) : Reveal.Record :=
  ⟨nodeLo0 x, nodeLo1 x, BitVec.ofNat 64 (nodeHiBit x)⟩

/-- The upper limb occupies one 32-bit slot in the second array.
The equation constrains all 32 bits read by LWU. -/
def Stored (s : MachineState) (k : Nat) (x : Node) : Prop :=
  s.getMem (LeafMark.low k) = nodeLo0 x ∧
  s.getMem (LeafMark.low k + 8) = nodeLo1 x ∧
  s.getWord32 (LeafMark.high k) = BitVec.ofNat 32 (nodeHiBit x)

theorem stored_iff : Stored s j x ↔ Retained.read s j = record x := by
  simp only [Stored, Retained.read, record, Reveal.Record.mk.injEq]
  have hi : (BitVec.ofNat 32 (nodeHiBit x)).zeroExtend 64 =
      BitVec.ofNat 64 (nodeHiBit x) := by unfold nodeHiBit; split <;> rfl
  rw [← hi]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨congrArg _, fun eq => ?_⟩
  apply BitVec.eq_of_toNat_eq
  have val := congrArg BitVec.toNat eq
  change (BitVec.setWidth 64 _).toNat = (BitVec.setWidth 64 _).toNat at val
  rwa [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide)] at val

theorem live_eq (regs : NodeRegs v .x13 .x14 .x15 x) : Retained.live v = record x := by
  rw [Retained.live, regs.1, regs.2.1, regs.2.2, record]
  unfold nodeHiBit
  split <;> rfl

/-- One leaf, at every actual step of all its chains. -/
def Loaded (s : MachineState) (f : Nat) (lf : Leaf) : Prop :=
  ∀ i < 22, ∀ j < width i,
    Stored s (LeafMark.index f i j) ((lf.getD i []).getD j 0)

/-- Remaining chain-computation obligation. This refers to the live
registers at the earlier stores, independently of any disclosure. -/
def Labels (h : Hash) (s t : MachineState) (n f : Nat) (lf : Leaf) : Prop :=
  ∀ i < 22, ∀ j < width i, ∀ v, Retained.Visit h s t n f i j v →
    NodeRegs v .x13 .x14 .x15 ((lf.getD i []).getD j 0)

theorem Loaded.of_trace (marks : Retained.Range h s t 0 389340 n)
    (hf : f < 412) (labels : Labels h s t n f lf) : Loaded t f lf := by
  intro i hi j hj
  obtain ⟨v,visit,value⟩ := Retained.all_marks marks hf hi
    (show j ≤ LeafMark.last i by rw [last_eq]; omega)
  exact stored_iff.mpr (value.trans (live_eq (labels i hi j hj v visit)))

theorem Loaded.keep (bank : Loaded s f lf) (hf : f < 412) (kept : Retained.Kept s t) :
    Loaded t f lf := by
  intro i hi j hj
  rw [stored_iff, kept _ (LeafMark.index_lt hf hi (by rw [last_eq]; omega))]
  exact stored_iff.mp (bank i hi j hj)

/-- Between the mark stores and the reveal, only the selected 22
split records must survive. -/
def Source (s : MachineState) (lf : Leaf) (ds : List Nat) : Prop :=
  ∀ i < 22, Stored s (LeafMark.index (Retained.selectedLeaf s) i (step ds i))
    ((lf.getD i []).getD (step ds i) 0)

theorem Loaded.source (bank : Loaded s (Retained.selectedLeaf s) lf)
    (d : Decoded s ds) : Source s lf ds := by
  intro i hi
  have := d.valid hi
  exact bank i hi _ (by omega)

theorem Loaded.selected (bank : Loaded t (Retained.selectedLeaf s) lf)
    (kept : Retained.SelectionsKept t s) (d : Decoded s ds) : Source s lf ds := by
  intro i hi
  have eq := kept i hi
  rw [Retained.offset_eq, d.step_eq hi] at eq
  have := d.valid hi
  rw [stored_iff, eq]
  exact stored_iff.mp (bank i hi _ (by omega))

theorem Source.value (src : Source s lf ds) (d : Decoded s ds) (shape : Shape lf)
    (hi : i < 22) : Reveal.Top.value (Retained.selectedLeaf s) i s =
      record ((disclose3 lf ds).getD i 0) := by
  rw [Retained.read_eq, d.step_eq hi, d.get shape hi]
  exact stored_iff.mp (src i hi)

#print axioms stored_iff
#print axioms Loaded.of_trace
#print axioms Loaded.selected
#print axioms Source.value
end Alias29.U2752.Signer.HT3Disclose
