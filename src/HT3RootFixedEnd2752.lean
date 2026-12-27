import HT3RootFixed2752
import HT3RootSigner2752
import TreeLeafFixed2752
import EvaluatedHalt
import EvaluatedExecuteMono

/-! Execute the continuations of the root return with the same fixed
answer function. Keygen publishes a key on either branch. Signing halts
on a miss and reaches save_top on a hit. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (prepared)
open TopCombine (First NoRows)
open Keygen.RootPackets (Pair)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1350000

variable {mode : Mode} {s t u : MachineState} {ra : Word}
variable {l r k : Nat} {x : Option Pair}

open Keygen.Image2752 (entryWords rootWords treeWords)
open Keygen.RootPackets (Nodes PackInput)
open Alias29.Images.Pk (root pkRootOf)

/-- From the link return to the last ECALL. The three replies, key
packing and publication all refer to the same pair and HASH. -/
theorem publish_fixed {p : Pair} (pc : s.pc = 0x1020) (nodes : Nodes s p) (h : Hash) :
    ∃ u, Runs .keygen h s u 73 484 3 ∧
      Keygen.Written images2752 u (evalWithAnswerFn h (root p)) := by
  have all : CodeAt Keygen.Image2752.image 4128 rootWords :=
    CodeAt.of_append (pre := entryWords) (post := treeWords) rfl 4128 rfl (by decide)
  have first : CodeAt Keygen.Image2752.image 4128 Keygen.RootPackets.code :=
    CodeAt.sub all 0 35 (by decide)
  have second : CodeAt Keygen.Image2752.image (4128 + 140) RootPack.code :=
    CodeAt.sub all 35 34 (by decide)
  have last : CodeAt Keygen.Image2752.image (4128 + 140 + 136) RootPack.haltCode :=
    CodeAt.sub all 69 5 (by decide)
  have sim := Keygen.RootPackets.run first pc nodes
  obtain ⟨t,path,here,z,args,key⟩ := TreeLeaf.fixed_prefix (cost := ⟨35,431,3,3⟩)
    (P := fun t pk => t.pc = 4128 + 140 ∧ ∃ z, PackInput t p z ∧ pk = pkRootOf p z)
    (sim.conseq le_rfl (fun _ _ _ a _ => ⟨⟨a.1,a.2.2.2⟩,a.2.2.1⟩)) h
  have front : Runs .keygen h s t 35 431 3 := path
  obtain ⟨v,pack,atStore,out,_⟩ :=
    RootPack.run second t p z here args.dst args.sum args.five args.answer
  obtain ⟨u,store,written⟩ := RootPack.finish (sub := images2752) last rfl atStore
    out.regLow out.regHigh
  rw [key]
  exact ⟨u,LeafAll.join front (LeafAll.steps (pack.trans store)),written⟩

/-- The final cycle includes HALT. An exhausted search supplies the
zero pair to exactly the same three calls. -/
theorem keygen_fixed (a : Ready s 0x1148 0x1020 l r) (h : Hash) :
    ∃ t x k u, Decision s t 0x1020 l r x k ∧ Runs .keygen h s t k k 0 ∧
      Runs .keygen h s u (k+73) (k+484) 3 ∧
      readBuffer u 32 16 = evalWithAnswerFn h (root (x.getD (0,0))) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image (fuel+(k+74)) s) =
        ⟨.success,u,k+485,3⟩ := by
  obtain ⟨t,x,k,d,_,scan⟩ := Ready.fixed (mode := .keygen) a h
  obtain ⟨u,tail,op,stop,ok,key⟩ := publish_fixed d.returned.pc d.returned.limbs h
  have run : Runs .keygen h s u (k+73) (k+484) 3 := LeafAll.join scan tail
  refine ⟨t,x,k,u,d,scan,run,key,fun fuel => ?_⟩
  have last : evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image (fuel+1) u) =
      ⟨.success,u,1,0⟩ := evaluated_halt_success h fuel op stop ok
  rw [show fuel+(k+74) = fuel+1+(k+73) by omega]
  exact (run (fuel+1)).trans (congrArg (fun e => e.charge (k+484) 3) last)

theorem keygen_blocks (a : Ready s 0x1148 0x1020 l r) (h : Hash) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤ 3 := by
  obtain ⟨_,_,k,_,_,_,_,_,done⟩ := keygen_fixed a h
  have le := (evaluated_execute_mono Keygen.Image2752.image h fuel s (k+74)).2
  rw [done] at le
  exact le

/-- The success branch always reaches the first instruction of save_top.
Only the subsequent 822-record copy needs the subtree address invariant. -/
theorem signer_fixed (a : Ready s 0x5808 0x1010 l r) (h : Hash) :
    (NoRows (prepared s) l r ∧ ∃ t, Root.Returned s t 0x1010 0 (0,0) ∧
      Runs .sign h s t (Root.missCost l r) (Root.missCost l r) 0 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute Signer.image (fuel+(Root.missCost l r+5)) s) =
        ⟨.failure,Signer.Scan.halt (t.setPC 0x136c),Root.missCost l r+5,0⟩) ∨
    ∃ i j t, Root.Accepted s t 0x1010 l r i j ∧
      Runs .sign h s t (Root.successCost r i j) (Root.successCost r i j) 0 ∧
      Runs .sign h s (t.setPC 0x1018) (Root.successCost r i j+1) (Root.successCost r i j+1) 0 ∧
      (Root.Readable s i j → ∃ u, Signer.SaveTop.Done (t.setPC 0x1018) u (Root.sources s i j) ∧
        Runs .sign h s u (Root.copyCost r i j) (Root.copyCost r i j) 0) := by
  obtain ⟨t,x,k,d,_,scan⟩ := Ready.fixed (mode := .sign) a h
  cases d with
  | miss empty out =>
    refine .inl ⟨empty,t,out,scan,fun fuel => ?_⟩
    rw [show fuel+(Root.missCost l r+5) = fuel+5+Root.missCost l r by omega]
    have last := Signer.Entry.failure (t := t) out.pc out.flag h fuel
    exact (scan (fuel+5)).trans (congrArg (fun e => e.charge (Root.missCost l r) 0) last)
  | @hit i j out =>
    have st := Signer.Entry.selected (t := t) out.pc (by rw [out.flag]; decide)
    have entered := LeafAll.join scan (LeafAll.steps st)
    refine .inr ⟨i,j,t,out,scan,entered,fun valid => ?_⟩
    obtain ⟨u,save,done⟩ := Signer.SaveTop.run rfl (out.selected valid)
    exact ⟨u,done,LeafAll.join entered (LeafAll.steps save)⟩

#print axioms publish_fixed
#print axioms keygen_fixed
#print axioms keygen_blocks
#print axioms signer_fixed
end Alias29.U2752.HT3.Last
