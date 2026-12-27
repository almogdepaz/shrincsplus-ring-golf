import HT3LaunchRefill2752

/-! A miss at 64 requests the next record at 128. Exhausting
128's saved row in turn requests the next record at 256. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s o t u v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

def refillWrites := (addr 128+24) :: writes64

structure Retry (m : Mode) (s z y : MachineState) : Prop
    extends Seeking m s y refillWrites 256 where
  step64 : word y (addr 64) 24 = 2
  cursor64 : word y (addr 64) 28 = 0
  step128 : word y (addr 128) 24 = 2
  cursor128 : word y (addr 128) 28 = 0
  start : word y (addr 256) 0 = 0x48f450
  finish : (word y (addr 256) 4).toNat = 0x48f470
  row : DrawRow y 256
  keep : ∀ q, q ≠ addr 128+24 → y.getMem q = z.getMem q
  trace : ∃ p q, Steps m.image z 18 18 p ∧ Seeking m s p writes64 128 ∧ Kept z p ∧
    Refill p ∧ Steps m.image p 30 30 q ∧ Drained m s p q writes64 128 ∧
    Steps m.image q 18 18 y ∧ Kept q y

theorem Decision64.retry (d : Decision64 m h s t u v x z) (r : Loaded m h seed ra sp s)
    (a : FourthSeek m h s o k) (b : SecondInsertion m h s o t u)
    (miss : label x 0x3c5790 ≠ label x 0x3c3030) :
    ∃ y, Steps m.image z 66 66 y ∧ Retry m s z y := by
  obtain ⟨_,pc,step,cur⟩ := d.compared.outcome.resolve_left (fun eq => miss eq.1)
  have start : Seeking m s z writes64 64 :=
    ⟨pc,d.compared.frame,d.compared.mode,by unfold writes64; decide,d.live⟩
  obtain ⟨p,down,child,old⟩ := (d.row r start).down start step rfl cur
  have read := d.refill a b old
  have row : DrawRow p 128 := by
    apply draw_row child r (by decide) (by decide) (by unfold untouched writes64; decide)
      (by unfold untouched writes64; decide)
    rw [read.finish]
    decide +kernel
  obtain ⟨q,drain,advance⟩ := row.drain child read.step
    (by rw [read.cursor,read.left]; rfl) (by rw [read.cursor]; decide)
    (by rw [read.right]; unfold Span; decide)
  obtain ⟨y,last,next,kept⟩ := advance.down row
  have changed (i : Word) (ne : i ≠ addr 128+24) : y.getMem i = p.getMem i :=
    (congrFun kept.mem i).trans (advance.keep i ne)
  have same (i : Word) (ne : i ≠ addr 128+24) : y.getMem i = z.getMem i :=
    (changed i ne).trans (congrFun old.mem i)
  have finish : (word y (addr 256) 4).toNat = 0x48f470 := by
    rw [word,changed _ (by decide)]
    exact read.leftEnd
  refine ⟨y,(down.trans drain).trans last,next,?_,?_,?_,?_,?_,finish,?_,same,
    p,q,down,child,old,read,drain,advance,last,kept⟩
  · rw [word,same _ (by decide)]; exact step
  · rw [word,same _ (by decide)]; exact cur
  · rw [word,MachineState.getMem,kept.mem]; exact advance.step
  · rw [word,MachineState.getMem,kept.mem]; exact advance.cursor
  · rw [word,changed _ (by decide)]; exact read.left
  · apply draw_row next r (by decide) (by decide) (by unfold untouched writes64; decide)
      (by unfold untouched writes64; decide)
    rw [finish]
    decide +kernel

#print axioms Decision64.retry
end Alias29.U2752.HT3.Launch.Group
