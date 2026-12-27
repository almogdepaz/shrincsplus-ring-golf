import SignHT3SavedRoot
import SignPathPads

/-! Relate the packer's input words at the selected scan, the decoded
entry and the HT2 call to the same incoming HT3 root state. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.Contest Uniform2752
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s old u v : MachineState} {S : OpenScan} {t : Top2752 S.toScan}
  {p : Place} {o : Opened} {h : Hash} {n k : ℕ} {fs : Loop.History Place} {a : BitVec 256}

/-- In particular the entire packing region [0x70000, 0x710e0) is
unchanged up to the live scan issuing the admitted digest. -/
theorem High.fields (frame : High s old) (x : Word) (lo : 0x70000 ≤ x.toNat) :
    old.getMem x = s.getMem x := frame x (by omega)

theorem High.pads (frame : High s old) (zero : PathWire.ZeroPads s) : PathWire.ZeroPads old :=
  (PathWire.same_of_range (fun x lo _ => frame.fields x (by omega))).zero zero

/-- The actual salt is installed by the decoder. The HT3 opening then
writes its fixed fields and strip, preserving all 36 padding words. -/
structure Packing (entry s old u v : MachineState) (h : Hash) (n : ℕ) : Prop where
  before : High s old
  scanPads : PathWire.ZeroPads old
  decoded : ∀ x : Word, 0x70010 ≤ x.toNat → u.getMem x = s.getMem x
  decodedPads : PathWire.ZeroPads u
  opened : ∀ x : Word, 0x70010 ≤ x.toNat → Protected x → v.getMem x = s.getMem x
  openedPads : PathWire.ZeroPads v
  salt :
    let r := Loop.nonce (Loop.baseOf entry h) (2^25) n
    v.getMem 0x70000 = BitVec.ofNat 64 r.val ∧
      v.getMem 0x70008 = BitVec.ofNat 64 (r.val / 2^64)

theorem packing (frame : High s old) (zero : PathWire.ZeroPads s)
    (hit : AttachedEntry entry h old u n k a p) (at2 : AtHT2 u v S t p o) :
    Packing entry s old u v h n := by
  have fields (x : Word) (lo : 0x70010 ≤ x.toNat) : u.getMem x = s.getMem x :=
    (attached_fields hit x lo).trans (frame.fields x (by omega))
  have pads := frame.pads zero
  have decoded := (PathWire.attached hit).zero pads
  refine ⟨frame, pads, fields, decoded, fun x lo hx => (at2.out.frame x hx).trans (fields x lo),
    (PathWire.same_of_frame at2.frame).zero decoded, ?_⟩
  rw [at2.out.frame 0x70000 (by unfold Protected; decide),
    at2.out.frame 0x70008 (by unfold Protected; decide)]
  exact hit.salt

/-- Extract the live scan, decoder, opening and field frame together,
without identifying witnesses from separate existential results. -/
theorem Preserved.details (done : Preserved s entry tree v S t h n k fs p)
    (zero : PathWire.ZeroPads s) :
    let q := S.pair t.out
    ∃ old tape u o, Live entry h (TopTokens.mark q) (withMemory entry h (projection tree q))
        (n+1) (k+1) (fs, tape) old ∧
      AttachedEntry entry h old u n k (h (SaltWire.index entry h (2^25 - (n+1)))) p ∧
      AtHT2 u v S t p o ∧ Packing entry s old u v h n ∧
      Cache tree u q ∧ Cache tree v q ∧
      ∀ x, RetryWord x ∨ Bitmap.Region x ∨ region x → v.getMem x = old.getMem x := by
  obtain ⟨old, tape, live, frame, u, o, hit, at2, cache⟩ := done
  exact ⟨old, tape, u, o, live, hit, at2, packing frame zero hit at2, cache⟩

#print axioms High.fields
#print axioms High.pads
#print axioms packing
#print axioms Preserved.details
end Alias29.U2752.Signer.Scan.HT3.Opening
