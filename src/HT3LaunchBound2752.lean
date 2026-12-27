import HT3LaunchStatic2752
import HT3PendingKeygen2752

/-! Keygen bounds from the first parent seek to each supported final
phase. Execution can exhaust its fuel on either side of the cut. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

variable {s t : MachineState} {h : Hash} {cost n aux : Nat}
  {p : OracleComp HashSpec PublicKey}

theorem finish (path : Keygen.FinalPath images2752 t p n aux) (h : Hash) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel t)).compressions ≤ n := by
  have proof : ExecSim (fun e _ _ _ => e.compressions = n)
      (Riscv.execute (images2752.image .keygen) (fuel+(aux+n+1)) t) p := by
    apply path.sim.halt (by omega)
    rintro _ _ _ ⟨⟨op,mode,_,_⟩,eq,_,_⟩ _
    exact ⟨op,mode,eq⟩
  exact (evaluated_execute_mono _ h fuel t (aux+n+1)).2.trans (proof.eval h).le

/-- The two child arrays also preserve their START words through the
first record and both empty scans. COMPLETE need not be stable. -/
theorem Loaded.starts {seed : BitVec 128} {sp ra : Word} {m : Mode}
    (a : Loaded m h seed ra sp s) :
    ∃ u v, Frames.Heap 823 u v ∧ read s 0x92100 = read v 0x92100 ∧
      read s 0x92140 = read v 0x92140 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stored,parent⟩ := a.trace
  obtain ⟨u,v,heap,keep⟩ := stored.snapshot.init
  refine ⟨u,v,heap,?_,?_⟩
  all_goals
    unfold TopBatch.read MachineState.getWord32
    rw [parent.keep _ (by decide) (by decide),keep _ (by decide) (by decide)]

/-- The intervening run keeps the two START words, but supplies
the completed lengths and the current frame-2 seek position. -/
structure Partial (s t : MachineState) (i j : Nat) : Prop where
  four : read t 0x92100 = read s 0x92100
  five : read t 0x92140 = read s 0x92140
  left : i ≤ 1492
  right : j ≤ 1492
  end4 : read t 0x9212c = read t 0x92100 + 32*i
  end5 : read t 0x9216c = read t 0x92140 + 32*j
  next : PendingRead.step t ≤ i+j
  cursor : PendingRead.cur t = 0 ∨
    (PendingRead.step t < i+j ∧ PendingRead.Address (PendingRead.cur t))

theorem Partial.ready {i j : Nat} {seed : BitVec 128} {sp ra : Word} {m : Mode}
    (a : Partial s t i j) (init : Loaded m h seed ra sp s) : PendingRead.Ready t := by
  obtain ⟨u,v,heap,four,five⟩ := init.starts
  have sum := Nat.add_le_add a.left a.right
  apply PendingRead.ready_of_lengths heap (a.four.trans four) (a.five.trans five)
    a.left a.right a.end4 a.end5 (a.next.trans sum)
  exact a.cursor.imp id (fun x => ⟨lt_of_lt_of_le x.1 sum,x.2⟩)

inductive Tail (s : MachineState) : MachineState → Nat → Prop where
  | right {t : MachineState} {z : Before.Counts} (pc : t.pc = 0x15f8)
      (keep : Before.Preserved s t) (lists : Before.Incoming t z) (ready : Before.Closed t z) :
      Tail s t 14369
  | pending {t : MachineState} {z : Before.Counts} {i j : Nat} (pc : t.pc = 0x15f8)
      (keep : Before.Preserved s t) (lists : Before.Incoming t z) (data : Partial s t i j) :
      Tail s t (21552-z.k)
  | left {t : MachineState} {g : Loop.Layout} {m n : Nat} (pc : t.pc = 0x15f8)
      (fields : Last.Installed s t 0x1020 n) (input : Loop.Input g 0x92040 m t) :
      Tail s t 7186
  | root {t : MachineState} {m n : Nat} (ready : Root.Ready t 0x1148 0x1020 m n)
      (align : ∀ i j, TopCombine.First (TopBatch.prepared t) m n i j → Root.Aligned t i j) :
      Tail s t 3
  | pack {t : MachineState} {pk : OracleComp HashSpec PublicKey} {ordinary : Nat}
      (path : Keygen.FinalPath images2752 t pk 3 ordinary) : Tail s t 3

theorem Tail.bound {seed : BitVec 128} {sp : Word} (path : Tail s t cost)
    (init : Loaded .keygen h seed 0x1020 sp s) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel t)).compressions ≤ cost := by
  obtain ⟨initial,a,v,heap,fields⟩ := init.initial
  cases path with
  | right pc keep lists ready => exact Before.keygen_bound pc (initial.move keep) lists ready h fuel
  | pending pc keep lists data =>
    exact PendingRead.keygen_bound pc (initial.move keep) lists (.inr (data.ready init)) h fuel
  | @left g m n pc f input =>
    have x : Last.Installed v t 0x1020 n := by
      refine { f with staticFields := ?_ }
      intro i hi
      refine (f.staticFields i hi).trans (fields i ?_)
      have sub : ∀ i ∈ [0x92050,0x92080,0x920b0,0x920b8,0x920f0],
          i ∈ 0x920f4 :: Before.fixed := by decide
      exact sub i hi
    exact Last.keygen_bound heap x pc input h fuel
  | root ready align =>
    rcases Root.keygen ready align with ⟨_,path⟩ | ⟨_,_,_,_,path⟩
    · exact finish path h fuel
    · exact finish path h fuel
  | pack path => exact finish path h fuel

/-- The traversal between the first parent seek and one of the
verified tails. The budget pays for the actual middle run plus
the particular tail reached. -/
def Middle (sk : SecretKey) (h : Hash) (budget : Nat) :=
  ∀ s, Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
      (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) s →
    ∃ t i j k c, Runs .keygen h s t i j k ∧ Tail s t c ∧ k + c ≤ budget

theorem keygen_blocks {sk : SecretKey} {budget : Nat} (run : Middle sk h budget)
    (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel
      (initialState images2752 .keygen sk))).compressions ≤ 380724 + budget := by
  obtain ⟨s,i,j,front,_,_,data⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨t,a,b,k,c,path,out,price⟩ := run s data
  have e := LeafAll.join front path fuel
  have bound := out.bound data fuel
  refine (evaluated_execute_mono _ h fuel _ (i+a)).2.trans ?_
  change (evalWithAnswerFn h (Riscv.execute Mode.keygen.image (fuel+(i+a))
    (initialState (submission Keygen.Image2752.image Signer.image Verifier.image)
      .keygen sk))).compressions ≤ _
  rw [e, Execution.charge_compressions]
  change 380724 + k +
    (evalWithAnswerFn h (Riscv.execute Keygen.Image2752.image fuel t)).compressions ≤ _
  omega

#print axioms Partial.ready
#print axioms keygen_blocks
#print axioms Tail.bound
end Alias29.U2752.HT3.Launch
