import HT3ResumeFour2752
import HT3ResumeLengths2752

/-! Finish both HT3 callers from frame 5 without requiring closed
frames 4 or 3. Only the batch suffix is claimed here. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

open Grandchild (Installed)
open PendingRead (FinalCost)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open OracleComp
variable {s : MachineState} {im : Image} {b ra : Word} {z : FrameFive.Sizes}

def limit (z : FrameFive.Sizes) :=
  Loop.budget z.layout 1492 + (budget (2984+1492)+after4 (z.next 0 (by decide)))

def blocks (z : FrameFive.Sizes) :=
  24533-z.k + (1492-z.old4) + (7183-z.r)

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) :
    Run im s ra (limit z) (blocks z) := by
  have price : blocks z = z.layout.cap + (1492-z.old4 + blocks4 (z.next 0 (by decide))) := by
    change _ = 1492 + (1492-z.old4 + (1492 + ((7183-z.r) + (21549-z.k))))
    have := z.two
    unfold blocks
    omega
  rw [price]
  refine Run.batch_then code pc (v.batch p h) ?_
  intro t ys c out
  obtain ⟨here,m⟩ := FrameFive.transfer p out
  have safe : ∀ l : Level, ∀ q ∈ watched l, FrameFive.Outside q := by
    intro l; cases l <;> decide
  exact four (z := z.next _ m.count) code ret here (m.mem.installed p m.regs)
    (m.input v) m.mode ((m.mem _ (by decide)).trans h.limit4)
    (a.keep (fun q hq => m.mem _ (safe _ q hq)))
    (d.keep (fun q hq => m.mem _ (safe _ q hq)))

theorem signer (pc : s.pc = 0x5cb8) (p : Installed s 0x1010) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) :
    Run Signer.image s 0x1010 (limit z) (blocks z) :=
  reach Matched.signer TopCall.signer pc p h v a d

theorem run (pc : s.pc = 0x15f8) (p : Installed s 0x1020) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, limit z + 98 ≤ fuel →
      ExecSim (FinalCost (limit z) (blocks z)) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) :=
  (reach Matched.keygen TopCall.keygen pc p h v a d).keygen_halt

theorem keygen_bound (pc : s.pc = 0x15f8) (p : Installed s 0x1020) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤
      24536-z.k + (1492-z.old4) + (7183-z.r) := by
  have := z.two
  exact ((reach Matched.keygen TopCall.keygen pc p h v a d).keygen_bound hash fuel).trans
    (by unfold blocks; omega)

/-- The initial heap supplies four additional START words. The
intervening traversal must preserve them and present the two completed
child arrays and bounded cursors on each resumed frame. -/
theorem installed_bound (pc : s.pc = 0x1158) (link : s.getMem 0xb2000 = 0x1020) :
    ∃ t u k c, Steps Keygen.Image2752.image s 9 9 t ∧ TopCall.Ports 0x1148 s t ∧
      Steps Keygen.Image2752.image t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧
      Frames.Exit 0x117c t u ∧ Before.Initial u 0x1020 ∧
      ∀ v z, Before.Preserved u v → Grandchild.Same u v → FrameFive.Same u v → retained u v →
        v.pc = 0x15f8 → FrameFive.Input v z → Lists .four v → Lists .three v →
        ∀ hash fuel, (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel v)).compressions
          ≤ 24536-z.k + (1492-z.old4) + (7183-z.r) := by
  obtain ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready⟩ :=
    Before.install TopCall.keygen Frames.keygen_at pc link
  exact ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready,
    fun _ _ keep same extra saved here v a d =>
      keygen_bound here ⟨ready.move keep,t,u,exit.heap,same⟩ (FrameFive.header exit.heap extra) v
        (a.ready exit.heap saved) (d.ready exit.heap saved)⟩

#print axioms reach
#print axioms signer
#print axioms run
#print axioms keygen_bound
#print axioms installed_bound
end Alias29.U2752.HT3.Resume
