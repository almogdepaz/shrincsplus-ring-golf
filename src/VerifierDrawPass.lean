import VerifierDrawTail
import SplitDecoderDraw

/-! Decoder entry at 8420. The machine still holds the full quotient.
Its reduction modulo the layer carry count gives the specified carry. -/
namespace Alias29.U2752.Verifier.DrawEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Accepted)
open Uniform2752.CountScreen.Draw (read decode)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
open Uniform2752.CountScreen (newNX newCT)
open Uniform2752.CountScreen.Draw (decode_eq readback)

abbrev ResultAt (l : Fin 4) := Uniform2752.CountScreen.Draw.Entry l.val

variable {s t : MachineState} {a : Accepted} {l : Fin 4} {p : Pair}
  {ans : BitVec 256} {d : ResultAt l}

theorem keep (e : Entry s a l p) (f : LayerDraw.Frame s t l) : Data t a := by
  apply e.data.keep
  · intro q lo hi
    exact f.outside q (by omega) (by intro eq; rw [eq] at hi; contradiction)
  · intro q lo
    unfold rows base at lo
    exact f.outside q (by omega) (by intro eq; rw [eq] at lo; contradiction)

theorem decoderCode (pc : t.pc = 8420) : CodeAt image t.pc SplitDecoder.code := by
  rw [pc]
  exact LayerDraw.partAt 61 73 (by decide)

structure Decoder (s t : MachineState) (a : Accepted) (l : Fin 4) (p : Pair)
    (ans : BitVec 256) (d : ResultAt l) : Prop where
  entry : Entry s a l p
  gate : LayerDraw.Gate s t l (read ans)
  regs : RegsPreserved LayerDraw.clobber s t
  decoded : decode l.val (read ans) = some d
  data : Data t a
  pc : t.pc = 8420
  carry : (t.getReg .x29).toNat % newCT l.val = d.carry
  index : (RankFront.rank l (read ans)).toNat = d.index
  tree : t.getReg .x27 = DrawEntry.tree a l
  leaf : (t.getReg .x26).toNat = DrawEntry.leaf a l

theorem Entry.pass (e : Entry s a l p) (g : LayerDraw.Gate s t l (read ans))
    (regs : RegsPreserved LayerDraw.clobber s t) (dec : decode l.val (read ans) = some d) :
    Decoder s t a l p ans d := by
  have ok : decode l.val (read ans) ≠ none := by rw [dec]; simp
  refine ⟨e,g,regs,dec,keep e g.toFrame,g.accept ok,?_,?_,
    g.tree.trans (e.data.address l).1, (congrArg BitVec.toNat g.leaf).trans (e.data.address l).2.1⟩
  · rw [g.quotient]
    rw [decode_eq l.isLt] at dec
    split at dec <;> cases dec
    rfl
  · rw [(RankFront.rank_eq _ _).1]
    rw [decode_eq l.isLt] at dec
    split at dec <;> cases dec
    rfl

theorem Decoder.code (r : Decoder s t a l p ans d) : CodeAt image t.pc SplitDecoder.code :=
  decoderCode r.pc

theorem Decoder.words (r : Decoder s t a l p ans d) :
    SplitDecoder.InputWords t l (read ans) :=
  ⟨r.gate.index,r.gate.quotient,r.gate.remainder⟩

theorem Decoder.rank (r : Decoder s t a l p ans d) :
    let z := BitVec.ofNat 112 d.index
    z.toNat = d.index ∧ z.toNat < newNX l.val ∧
    t.getReg .x5 = RankProduct.lo (z.setWidth 128) ∧
    t.getReg .x6 = RankProduct.hi (z.setWidth 128) := by
  rw [← r.index,(RankFront.rank_eq _ _).1]
  exact r.gate.rank

#print axioms decoderCode
#print axioms Entry.pass
#print axioms Decoder.words
#print axioms Decoder.rank
end Alias29.U2752.Verifier.DrawEntry
