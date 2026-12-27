import SignRoutePrefixRow

/-! Read back both halves of STEP/CUR after advance or selection.
Every other header and both pointer lists survive the store. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : MachineState} {h : Hash} {x : Word} {n : Nat}
open Uniform2752.Digest (Place)
open TopBatch (survivors Items word_read)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)

variable {g : HT3.Loop.Layout} {p : Place} {l : Layer} {a b i j k m r c : Nat}
variable {xs ys : List Nat} {vs : Items}
open TopBatch (read Valid)
open HT3.Loop (field)

variable {v : Counts l}
open WordMem (getWord32_eq extractWord32_replaceWord32_same extractWord32_replaceWord32_other)

/-- Conditions shared by the renewed seek and the matched label. -/
structure Node (v : Counts l) (xs : List Nat) (n i : Nat) (s : MachineState) : Prop
    extends Built l s xs where
  rows : Rows v s
  cursor : s.getReg .x4 = 0x92080
  mode : s.getReg .x7 = 1
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = 0x92040
  ports : TopHash.Ports s
  stored : read s (0x92080+4) = 0xc0000+32*n
  step : read s (0x92080+24) = i
  saved : Saved v s i

theorem Node.seek (d : Node v xs n i s) (pc : s.pc = seekPC l) (le : n ≤ cap l) :
    State v xs s n i :=
  ⟨⟨d.toBuilt,pc,d.cursor,d.mode,d.ctrl,d.root,d.ports⟩,d.rows,d.stored,d.step,d.saved,le⟩

private theorem wrote (q : State v xs s n i) (keep : TopSeek.Kept s u)
    (cur : u.getReg .x4 = 0x92080) {x : Word} (wr : TopSeek.Write u t x)
    (step : read t (0x92080+24) = j) (save : Saved v t j) :
    Node v xs n j t ∧ Transfer s t := by
  have mem (a : Word) (ne : a ≠ 0x92080+24) : t.getMem a = s.getMem a :=
    (wr.keep a (by rw [TopSeek.stateAddr,cur]; exact ne)).trans (congrFun keep.mem _)
  have same (z : Nat) (valid : Valid z) (ne : z ≠ 0x92080+24) (ne' : z ≠ 0x92080+28) :
      read t z = read s z := by
    unfold Valid at valid
    rw [TopBatch.read,TopBatch.read,getWord32_eq,getWord32_eq,mem]
    intro eq
    have val := congrArg BitVec.toNat eq
    rw [alignToDword_toNat,small (by omega),show (0x92080+24:Word).toNat = 0x92080+24
      from rfl] at val
    omega
  have fixed : Fixed l s t := by
    have := bounds l
    intro z valid range
    exact same z valid (by omega) (by omega)
  have regs := keep.regs.trans wr.regs (c := TopSeek.scratch) (fun _ e => e) (fun _ e => e)
  refine ⟨⟨fixed.built q.toBuilt,fixed.rows q.rows,wr.frame.trans cur,
    (regs _ (by decide)).trans q.mode,(regs _ (by decide)).trans q.ctrl,
    (regs _ (by decide)).trans q.root,⟨(regs _ (by decide)).trans q.ports.mode,
    (regs _ (by decide)).trans q.ports.src,(regs _ (by decide)).trans q.ports.bytes,
    (regs _ (by decide)).trans q.ports.dst,(regs _ (by decide)).trans q.ports.radix⟩,
    (same _ (by unfold Valid; decide) (by decide) (by decide)).trans q.stored,step,save⟩,
    regs _ (by decide),mem _ (by decide),mem _ (by decide),?_⟩
  intro x hx
  exact mem x (by rintro rfl; exact absurd hx (by unfold Safe; decide))

theorem State.advance (q : State v xs s n i) (live : i < v.total)
    (keep : TopSeek.Kept s u) (out : Advanced l i u t) :
    State v xs t n (i+1) ∧ Transfer s t := by
  obtain ⟨pc,y,same,cur,st,wr⟩ := out
  have val := wr.stored
  rw [TopSeek.incWord,TopSeek.stateAddr,cur,st] at val
  have step : read t (0x92080+24) = i+1 := by
    change (extractWord32 (t.getMem (0x92080+24)) 0).toNat = _
    have := v.short
    rw [val,(extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,BitVec.toNat_add_of_lt,small (by omega),
      show (1:Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
    rw [small (by omega),show (1:Word).toNat = 1 from rfl]
    omega
  have save : read t (0x92080+28) = 0 := by
    change (extractWord32 (t.getMem (0x92080+24)) 1).toNat = _
    rw [val,(extractWord32_replaceWord32_same _ _).2]; rfl
  obtain ⟨d,tr⟩ := wrote q (keep.trans same) cur wr step (.inl save)
  exact ⟨d.seek pc q.limit,tr⟩

theorem State.select (q : State v xs s n i) (live : i < v.total)
    (keep : TopSeek.Kept s u) (out : Found l i u t) :
    Node v xs n i t ∧ Transfer s t ∧ TopHash.PairReady t := by
  obtain ⟨_,left,right,y,j,same,cur,hj,wr⟩ := out
  have val := wr.stored
  rw [TopSeek.stateAddr,cur] at val
  have both := keep.trans same
  have step : read t (0x92080+24) = i := by
    rw [← q.step,← TopBatch.read_congr both.mem]
    change (extractWord32 (t.getMem (0x92080+24)) 0).toNat =
      (extractWord32 (y.getMem (0x92080+24)) 0).toNat
    rw [val,(extractWord32_replaceWord32_other _ _).2]
  have save : Saved v t i := by
    refine .inr ⟨live,j,hj,?_⟩
    change (extractWord32 (t.getMem (0x92080+24)) 1).toNat = _
    have := bases l i
    rw [val,(extractWord32_replaceWord32_same _ _).2,BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,small (by omega),Nat.mod_eq_of_lt (by omega)]
  obtain ⟨d,tr⟩ := wrote q both cur wr step save
  have span (x : Word) (e : LowerSeek.Entry x) : TopHash.Span x 16 := by
    unfold LowerSeek.Entry at e
    constructor <;> first | exact e.2.2 | unfold MEMORY_BYTES; omega | omega
  exact ⟨d,tr,d.ports,by rw [d.cursor,d.root]; decide,
    by rw [d.cursor]; constructor <;> decide,span _ left,span _ right⟩

#print axioms State.advance
#print axioms State.select

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
