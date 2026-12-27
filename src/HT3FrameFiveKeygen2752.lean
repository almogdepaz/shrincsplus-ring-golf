import HT3BatchContinue2752
import HT3FrameFiveSeek2752

/-! Continue the last frame-5 batch through frame 4, both children
of the root, the root scan and the keygen finish. -/
namespace Alias29.U2752.HT3.FrameFive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
open Grandchild (Installed)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

open PendingRead (Run FinalCost)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open OracleComp

variable {s : MachineState} {im : Image} {b ra : Word} {z : Sizes}

/-- Frame 3's closure test reads no frame-5 count. -/
def Third (s : MachineState) (z : Sizes) := Grandchild.Closed s (z.next 0 (by decide))

def tail (z : Sizes) := dispatch z + Grandchild.limit (z.next 0 (by decide))
def limit (z : Sizes) := Loop.budget z.layout 1492 + tail z

/-- Fresh and reused entries determine the filtered length. The
frame-2 budget already covers every admissible value of that length. -/
theorem same_limit (z : Sizes) (n : Nat) (le : n ≤ 1492) :
    Grandchild.limit (z.next n le) = Grandchild.limit (z.next 0 (by decide)) := rfl

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (h : Header s)
    (v : Input s z) (four : Closed s z) (three : Third s z) :
    Run im s ra (limit z) (24533-z.k) := by
  have price : 24533-z.k = z.layout.cap + (23041-z.k) := by
    change _ = 1492 + (23041-z.k)
    have := z.two
    omega
  rw [price]
  refine Run.batch_then code pc (v.batch p h) ?_
  intro t ys c out
  obtain ⟨u,st,here,installed,le,a,closed⟩ := handoff code p h v four three out
  have next := Grandchild.reach code ret here installed a closed
  rw [same_limit] at next
  exact Run.pre st next le_rfl

theorem signer (pc : s.pc = 0x5cb8) (p : Installed s 0x1010) (h : Header s)
    (v : Input s z) (four : Closed s z) (three : Third s z) :
    Run Signer.image s 0x1010 (limit z) (24533-z.k) :=
  reach Matched.signer TopCall.signer pc p h v four three

theorem run (pc : s.pc = 0x15f8) (p : Installed s 0x1020) (h : Header s)
    (v : Input s z) (four : Closed s z) (three : Third s z) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, limit z + 98 ≤ fuel →
      ExecSim (FinalCost (limit z) (24533-z.k)) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) :=
  (reach Matched.keygen TopCall.keygen pc p h v four three).keygen_halt

theorem keygen_bound (pc : s.pc = 0x15f8) (p : Installed s 0x1020) (h : Header s)
    (v : Input s z) (four : Closed s z) (three : Third s z) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤
      24536-z.k := by
  have := z.two
  exact ((reach Matched.keygen TopCall.keygen pc p h v four three).keygen_bound hash fuel).trans
    (by omega)

/-- Run the post-leaf setup. The middle traversal must retain the
listed words and reach full at frame 5 with the live counts and lists. -/
theorem installed_bound (pc : s.pc = 0x1158) (link : s.getMem 0xb2000 = 0x1020) :
    ∃ t u k c, Steps Keygen.Image2752.image s 9 9 t ∧ TopCall.Ports 0x1148 s t ∧
      Steps Keygen.Image2752.image t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧
      Frames.Exit 0x117c t u ∧ Before.Initial u 0x1020 ∧
      ∀ v z, Before.Preserved u v → Grandchild.Same u v → Same u v →
        v.pc = 0x15f8 → Input v z → Closed v z → Third v z →
        ∀ hash fuel, (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel v)).compressions
          ≤ 24536-z.k := by
  obtain ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready⟩ :=
    Before.install TopCall.keygen Frames.keygen_at pc link
  exact ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready,
    fun _ _ keep same extra here a four three =>
      keygen_bound here ⟨ready.move keep,t,u,exit.heap,same⟩ (header exit.heap extra) a four three⟩

#print axioms same_limit
#print axioms reach
#print axioms signer
#print axioms run
#print axioms keygen_bound
#print axioms installed_bound
end Alias29.U2752.HT3.FrameFive
