import SignNarrow2752
import SignHistoryBitmap
import SignStoreFrame

/-! The startup row is disjoint from the two history bitmaps,
both saved token words and the lookup table. -/

namespace Alias29.U2752.Signer.Narrow
open RiscvZkvm.Rv64 Uniform2752 Uniform2752.Digest Scan
set_option autoImplicit false

variable {s t : MachineState}

theorem Done.keeps (h : Done s t) : Stores.Keeps s t := by
  intro a ha
  have := ha.bounds
  exact h.frame a (by omega)

theorem Done.history (h : Done s t) {fs : Loop.History Place}
    (ok : Bitmap.inv fs (Bitmap.mem s)) : Bitmap.inv fs (Bitmap.mem t) := by
  apply Bitmap.preserve ok
  intro a ha
  unfold Bitmap.Region at ha
  exact h.frame a (by omega)

#print axioms Done.keeps
#print axioms Done.history

end Alias29.U2752.Signer.Narrow
