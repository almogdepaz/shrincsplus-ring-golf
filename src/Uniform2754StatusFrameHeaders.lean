import Uniform2754StatusCleanTail
import HT3FrameRead2752
/-!
# Status §2.3, per-hash route: every HT3 frame header is outside L, A and M

The installed header of frame j (`Frames.header`) is `…<<16 | …<<28 | 0x3200` for an inner frame
(low twelve bits 512) and `…<<16 | 0x3100` for a leaf frame (low twelve bits 256). So a pair or tip
packet read at a frame whose header word is still the installed one lies outside L, A and M
(`frame_hash_off`).

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Alias29.U2752.HT3.Launch.StatusClean
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses.HT3Words (hash_outside)

theorem inner_low (a b : Word) :
    ((a <<< (16 : Nat)) ||| (b <<< (28 : Nat)) ||| (0x3200 : Word)).toNat % 4096 = 512 := by
  have e : ((a <<< (16 : Nat)) ||| (b <<< (28 : Nat)) ||| (0x3200 : Word)).setWidth 12 =
      (0x200 : BitVec 12) := by
    ext i hi
    interval_cases i <;> simp [BitVec.getElem_setWidth] <;> decide
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth] at this
  exact this

theorem leaf_low (a : Word) : ((a <<< (16 : Nat)) ||| (0x3100 : Word)).toNat % 4096 = 256 := by
  have e : ((a <<< (16 : Nat)) ||| (0x3100 : Word)).setWidth 12 = (0x100 : BitVec 12) := by
    ext i hi
    interval_cases i <;> simp [BitVec.getElem_setWidth] <;> decide
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth] at this
  exact this

theorem frame_header_low (j : Nat) (first level : Word) :
    (Frames.header j first level).toNat % 4096 = 512 ∨
      (Frames.header j first level).toNat % 4096 = 256 := by
  unfold Frames.header
  split
  · exact .inl (inner_low _ _)
  · exact .inr (leaf_low _)

/-- A pair or tip packet at a frame with its installed header is outside L, A and M. -/
theorem frame_hash_off (s : MachineState) (j : Nat) (first level : Word)
    (hdr : TopHash.header s = Frames.header j first level) (q : Query)
    (hq : q = TopHash.packet (TopHash.pairWords s) ∨ q = TopHash.packet (TopHash.tipWords s)) :
    Off q := by
  apply hash_outside s q hq
  rw [hdr]
  rcases frame_header_low j first level with e | e
  · exact .inr (.inr (.inr (.inr (.inl e))))
  · exact .inr (.inr (.inl e))

#print axioms frame_header_low
#print axioms frame_hash_off

end Alias29.U2752.HT3.Launch.StatusClean
