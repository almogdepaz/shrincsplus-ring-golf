import SignRoutePrefixStore

/-! A mode-one comparison inserts the fresh record, scans for twins
and jumps directly to seek. The left allocation has exactly one
additional occupied slot. The partner cursor persists across HASH. -/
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
open HT3.Loop (startRead endRead)

theorem Node.slot (d : Node v xs n i s) : TopHash.slot s = w (0xc0000+32*n) :=
  (endRead s 0x92080 (by decide) (by decide) d.cursor).trans (congrArg w d.stored)

theorem Node.start (d : Node v xs n i s) : TopHash.start s = w 0xc0000 :=
  (startRead s 0x92080 (by decide) (by decide) d.cursor).trans (congrArg w d.fixed.leftStart)

theorem Node.table (d : Node v xs n i s) (room : n < cap l) :
    HT3.Matched.Table s n (radix l) := by
  have par : TopHash.parent s = w 0x92040 := by
    rw [TopHash.parent,d.cursor]
    exact (field s 0x92080 (by decide) (by decide) 20).trans (congrArg w d.rows.parent)
  have := bounds l
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [d.cursor]; constructor <;> decide
  · rw [par]; constructor <;> decide
  · rw [d.slot]; constructor <;> rw [small (by omega)] <;> try unfold MEMORY_BYTES
    all_goals omega
  · rw [d.cursor,d.slot,small (by omega),show (0x92080:Word).toNat = 0x92080 from rfl]
    omega
  · rw [par,d.slot,small (by decide),small (by omega)]
    omega
  · rw [d.cursor,d.start]; decide
  · rw [d.start]; decide
  · rw [d.start,d.slot,small (by decide),small (by omega)]
  · unfold Uniform2752.JoinLabel.Fits
    cases l <;> decide
  · rw [TopHash.modulus,par]
    exact (field s 0x92040 (by decide) (by decide) 12).trans (congrArg w d.rows.modulus)

theorem Node.inserted (d : Node v xs n i s) (room : n < cap l)
    {a : BitVec 256} (out : OwnerMatched.Inserted (seekPC l) (matchedIndex (seekPC l))
      s t a n (radix l)) : State v xs t (n+1) i ∧ Transfer s t := by
  have table := d.table room
  have cur := (out.regs .x4 (by decide)).trans d.cursor
  have b := bounds l
  have mem (x : Word) (pkt : x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat)
      (ne : x.toNat ≠ 0x92080)
      (away : x.toNat < 0xc0000 ∨ 0xc0000 + 32*cap l ≤ x.toNat) :
      t.getMem x = s.getMem x := by
    apply OwnerLoop.beyond table out x pkt
    · rw [d.cursor]
      exact fun eq => ne (by rw [eq]; rfl)
    · rw [d.start,d.slot,small (by decide),small (by omega)]
      omega
  have same (z : Nat) (valid : Valid z) (range : (0x92088 ≤ z ∧ z < 0x92180) ∨
      0x92040 ≤ z ∧ z < 0x92080 ∨ rightOut l ≤ z) : read t z = read s z := by
    unfold Valid at valid
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,mem]
    all_goals rw [alignToDword_toNat,small (by omega)]; omega
  have left : read t 0x92080 = read s 0x92080 := by
    have eq := out.startEq
    rw [startRead t 0x92080 (by decide) (by decide) cur,
      startRead s 0x92080 (by decide) (by decide) d.cursor,← BitVec.toNat_inj] at eq
    have lt (s : MachineState) : read s 0x92080 < 2^64 :=
      lt_trans (BitVec.isLt _) (by decide : 2^32 < 2^64)
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt t),
      Nat.mod_eq_of_lt (lt s)] at eq
    exact eq
  have fixed : Fixed l s t := by
    intro z valid range
    by_cases eq : z = 0x92080
    · rwa [eq]
    have := valid.1
    exact same _ valid (by omega)
  have endAt := out.endEq
  have lt : read t (0x92080+4) < 2^64 :=
    lt_trans (BitVec.isLt _) (by decide : 2^32 < 2^64)
  rw [endRead t 0x92080 (by decide) (by decide) cur,d.slot,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt lt,small (by omega)] at endAt
  have nd : Node v xs (n+1) i t := by
    refine ⟨fixed.built d.toBuilt,fixed.rows d.rows,cur,(out.regs _ (by decide)).trans d.mode,
      (out.regs _ (by decide)).trans d.ctrl,(out.regs _ (by decide)).trans d.root,
      ⟨out.receipt.mode,out.receipt.src,out.receipt.bytes,out.receipt.dst,out.receipt.radix⟩,
      by omega,(same _ (by unfold Valid; decide) (.inl (by decide))).trans d.step,?_⟩
    unfold Saved
    rw [same _ (by unfold Valid; decide) (.inl (by decide))]
    exact d.saved
  have pc : t.pc = seekPC l := by rw [out.pc,d.mode,OwnerMatched.destination]; rfl
  refine ⟨nd.seek pc room,out.regs _ (by decide),mem _ (by decide) (by decide) (.inl (by decide)),
    mem _ (by decide) (by decide) (.inl (by decide)),?_⟩
  intro x safe
  have := (profile l).2
  unfold Safe at safe
  exact mem x (by omega) (by omega) (by omega)

theorem Node.insert (h : Hash) (d : Node v xs n i s) (room : n < cap l)
    (pc : s.pc = loc (seekPC l) (matchedIndex (seekPC l))) (pair : TopHash.PairReady s) :
    ∃ t, RingRows.Run h s t 1 ∧ FixedSegment image h (Eq t) s 1 (67+7*n) ∧
      State v xs t (n+1) i ∧ Transfer s t ∧
      OwnerMatched.Inserted (seekPC l) (matchedIndex (seekPC l))
        s t (h (OwnerMatched.request s)) n (radix l) := by
  have site : OwnerMatched.Site (seekPC l) (matchedIndex (seekPC l)) :=
    .lower (LowerFrames.site l)
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  obtain ⟨t,k,bound,st,out⟩ := OwnerMatched.after_hash site pc pair (d.table room)
    (h (OwnerMatched.request s))
  have hash := RingRows.Run.hash (h := h) call.op call.ports.mode call.valid
    (by rw [call.input]; rfl)
  rw [call.input] at hash
  obtain ⟨q,tr⟩ := d.inserted room out
  refine ⟨t,(RingRows.Run.steps call.prep).trans (hash.trans (.steps st)),?_,q,tr,out⟩
  rw [d.mode,show TopTwins.charge 1 = 5 from rfl] at st
  let y := TopHash.pairState s (OwnerMatched.origin (seekPC l) (matchedIndex (seekPC l)))
  have one : (hashInput y).blocks = 1 := by rw [show hashInput y = _ from call.input]; rfl
  have tail : FixedSegment image h (Eq t) y 1 (47+(k+5)+0) := by
    rw [← one,← Nat.add_zero (hashInput y).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [show hashInput y = _ from call.input]
    exact .steps st (.next rfl)
  exact (FixedSegment.steps call.prep tail).weaken le_rfl (by omega)

#print axioms Node.table
#print axioms Node.insert

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
