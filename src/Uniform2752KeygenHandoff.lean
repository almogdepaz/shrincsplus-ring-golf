import Uniform2752KeygenFront
import HT3Launch2752

/-!
# The h-free keygen handoff at the first seek (pc 0x137c)

`Handoff0 sk w` is the state the per-branch launch hands to the middle run: `HT3.Launch.Loaded`
with every relation to one answer function removed. `Stored` and `Parent` are kept exactly as in
`HT3FirstEntry2752` / `HT3FirstReturn2752` (the stored answer is existential), so their existing
destructuring applies. `frame` ties every word the launch does not write to the keygen initial
state. `LaunchOutside` is the intersection of the regions kept by each launch piece:
* the loader and entry call keep all memory but `0xb2000` and `0xb2008` (`Invocation.mem`,
  `TopCall.Leaves.frame`);
* the leaf tree keeps `LeafAll.OutsideGroups .keygen 0` (`LeafAll.Returned.frame`);
* the first query and its record keep `< 0x2000`, `[0x2060, 0x92040)` and `≥ 0x4bbb70`
  (`FirstEntry.BelowHeap`, `FirstEntry.AboveRecord`);
* the return to seek keeps all but two heap words (`FirstEntry.Parent.keep`).

The heap `[0x92040, 0x4bbb70)` is written by the launch. Its frame words (64, 128, 129, 256,
261, …) are described by `shape`: `Stored.snapshot.init` (a `Frames.Heap 823`) and `Parent.keep`.
The words `0xb2000` (link), `0xb2008` (index) and the packet's tree word `0x2008` are separate
fields.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

/-- The words the keygen launch does not write. -/
def LaunchOutside (p : Word) : Prop :=
  p ≠ 0xb2000 ∧ p ≠ 0xb2008 ∧ LeafAll.OutsideGroups .keygen 0 p ∧
    (p.toNat < 0x2000 ∨ (0x2060 ≤ p.toNat ∧ p.toNat < 0x92040) ∨ 0x4bbb70 ≤ p.toNat)

/-- The h-free handoff at the first seek of the keygen launch. -/
structure Handoff0 (sk : SecretKey) (w : MachineState) : Prop where
  pc : w.pc = HT3.Launch.seek .keygen
  stack : w.getReg .x2 = BitVec.ofNat 64 (dataBase Keygen.Image2752.image)
  link : w.getMem 0xb2000 = 0x1020
  index : w.getMem 0xb2008 = 0
  tree : w.getMem 0x2008 = 0
  shape : ∃ s u a, HT3.FirstEntry.Stored s u a ∧ HT3.FirstEntry.Parent u w
  frame : ∀ p, LaunchOutside p → w.getMem p = (initialState images2752 .keygen sk).getMem p

theorem Handoff0.seek_pc {sk : SecretKey} {w : MachineState} (h : Handoff0 sk w) :
    w.pc = 0x137c := h.pc

end Alias29.U2752.KeygenPath
