import SignRouteGrandchildren

/-! The left child in mode one. STEP counts draws, CUR stores the
next partner pointer and END counts occupied slots. Each paired HASH
adds one slot. The filtered lengths are independent of COMPLETE. -/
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

def base4 (l : Layer) := 0xc0000+144*cap l
def base5 (l : Layer) := base4 l + 72*grand l

theorem bounds (l : Layer) :
    0xc0000+32*cap l ≤ rightOut l ∧ rightOut l ≤ base4 l ∧
    base4 l%8 = 0 ∧ base5 l%8 = 0 ∧ base4 l ≤ base5 l ∧
    base5 l+64*grand l+32 ≤ 2^24 ∧ grand l ≤ 20000 := by
  cases l <;> decide

structure Counts (l : Layer) extends Sizes l where
  first : Nat
  second : Nat
  limit4 : first ≤ grand l
  limit5 : second ≤ grand l

def Counts.total (v : Counts l) := v.first + v.second

theorem Counts.short (v : Counts l) : v.total ≤ 2*grand l ∧ v.total ≤ 40000 := by
  have := v.limit4
  have := v.limit5
  have := bounds l
  unfold total
  omega

def Counts.layout (v : Counts l) (n : Nat) (le : n ≤ cap l) : HT3.Loop.Layout :=
  { (Sizes.layout v.toSizes) with
    r := n
    slots := by
      change (0xc0000 : Nat)%4 = 0 ∧ 0xc0000+32*n ≤ 0xc0000+64*cap l
      omega }

def bit (i : Nat) := TopSeek.side (w i)
def partner (l : Layer) (i : Nat) := if bit i = 0 then base5 l else base4 l

theorem bits (i : Nat) : bit i = 0 ∨ bit i = 1 := by
  unfold bit TopSeek.side
  rw [← BitVec.toNat_inj,← BitVec.toNat_inj,BitVec.toNat_and,
    show (1 : Word).toNat = 1 from rfl,show (0 : Word).toNat = 0 from rfl,Nat.and_one_is_mod]
  omega

structure Rows (v : Counts l) (s : MachineState) : Prop extends LeftStatic l s where
  modulus : read s (0x92040+12) = radix l
  baseL : read s 0x92100 = base4 l
  baseR : read s 0x92140 = base5 l
  fullL : read s (0x92100+44) = base4 l+32*v.first
  fullR : read s (0x92140+44) = base5 l+32*v.second
  four : Available s (out4 l) (0x92100+52) v.four
  five : Available s (out5 l) (0x92100+116) v.five

def Saved (v : Counts l) (s : MachineState) (i : Nat) :=
  read s (0x92080+28) = 0 ∨
    (i < v.total ∧ ∃ j ≤ grand l, read s (0x92080+28) = partner l i+32*j)

structure State (v : Counts l) (xs : List Nat) (s : MachineState) (n i : Nat) : Prop
    extends AtLeft l s xs where
  rows : Rows v s
  stored : read s (0x92080+4) = 0xc0000+32*n
  step : read s (0x92080+24) = i
  saved : Saved v s i
  limit : n ≤ cap l

/-- The END word and STEP/CUR doubleword may be updated. The left
record region ends before the right output and both grandchild lists. -/
def Fixed (l : Layer) (s t : MachineState) :=
  ∀ z, Valid z → (0x92040 ≤ z ∧ z < 0x92180 ∧
    z ≠ 0x92080+4 ∧ z ≠ 0x92080+24 ∧ z ≠ 0x92080+28) ∨ rightOut l ≤ z →
    read t z = read s z

variable {v : Counts l}

theorem Fixed.built (e : Fixed l s t) (q : Built l s xs) : Built l t xs := by
  apply q.move
  intro z hz
  rcases hz with st|rfl|⟨al,lo,hi⟩
  · simp only [Static,List.mem_cons,List.not_mem_nil,or_false] at st
    rcases st with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact e _ (by unfold Valid; decide) (.inl (by decide))
  · exact e _ (by unfold Valid; decide) (.inl (by decide))
  · have := (profile l).2
    exact e _ ⟨al,by omega⟩ (.inr lo)

theorem Fixed.rows (e : Fixed l s t) (q : Rows v s) : Rows v t := by
  have := grand_bounds l
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,q.four.move ?_
    (fun z ok lo => e z ok (.inr (by omega))),q.five.move ?_
    (fun z ok lo => e z ok (.inr (by omega)))⟩
  all_goals rw [e _ (by unfold Valid; decide) (.inl (by decide))]
  exacts [q.kids,q.parent,q.empty,q.first,q.last,q.modulus,q.baseL,q.baseR,q.fullL,q.fullR]

theorem State.stage (q : State v xs s n i) (pc : t.pc = fullPC l)
    (cur : t.getReg .x4 = 0x92080) (keep : TopSeek.Kept s t) :
    Staged l (v.layout n q.limit) (radix l) (rightOut l) xs t := by
  have r := (keep.regs .x6 (by decide)).trans q.root
  have b := (keep.regs .x7 (by decide)).trans q.mode
  have ports : TopHash.Ports t := ⟨(keep.regs _ (by decide)).trans q.ports.mode,
    (keep.regs _ (by decide)).trans q.ports.src,(keep.regs _ (by decide)).trans q.ports.bytes,
    (keep.regs _ (by decide)).trans q.ports.dst,(keep.regs _ (by decide)).trans q.ports.radix⟩
  have eq : Fixed l s t := fun z _ _ => TopBatch.read_congr keep.mem z
  have built := eq.built q.toBuilt
  have next := eq.rows q.rows
  refine built.staged pc ?_ ((keep.regs _ (by decide)).trans q.ctrl) r rfl
  have bound : HT3.Loop.Bounds (v.layout n q.limit) 0x92040 (radix l) := by
    refine ⟨?_,?_,?_,?_⟩
    · change 0x2060 ≤ (0x92040 : Nat) ∧ 0x92040%8 = 0 ∧ 0x92040+64 ≤ 0x92080
      decide
    · change (0x92080 : Nat)%8 = 0 ∧ (0xc0000 : Nat)%8 = 0
      decide
    · change 0xc0000+32*(n + cap l) ≤ 0xc0000+64*cap l
      have := q.limit
      omega
    · unfold Uniform2752.JoinLabel.Fits
      cases l <;> decide
  refine ⟨bound,cur,by rw [cur,r]; decide,by rw [b]; decide,ports,(profile l).1,
    built.fixed.leftStart,(TopBatch.read_congr keep.mem _).trans q.stored,
    next.kids,next.parent,next.modulus,built.fixed.leftOut,next.empty,?_,next.first,
    next.four.endAt,next.last,next.five.endAt,next.four.span,next.five.span⟩
  change read t (0x92080+56) = 0xc0000+64*cap l+4*cap l
  rw [built.fixed.leftStop]
  omega

#print axioms State.stage

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Prefix
