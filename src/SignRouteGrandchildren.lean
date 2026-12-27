import SignRouteRightInput

/-! Use actual filtered lists at the grandchildren. Reading from these
lists supplies all four record-span premises of the two child builders. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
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

structure Available (s : MachineState) (address used length : Nat) : Prop where
  endAt : TopBatch.read s used = address + 4*length
  values : ∃ xs, Listed s address xs ∧ xs.length = length

theorem available {b : Word} (input : HT3.Loop.Input g a m s) (low : 0xc0000 ≤ g.a)
    (out : OwnerLoop.Batch h b r g a m s t vs n c) :
    Available t g.d (g.f+52) (survivors vs).length :=
  ⟨out.used,survivors vs,filtered input low out,rfl⟩

theorem Available.move (v : Available s a b n)
    (word : TopBatch.read t b = TopBatch.read s b)
    (keep : ∀ z, TopBatch.Valid z → a ≤ z → TopBatch.read t z = TopBatch.read s z) :
    Available t a b n := by
  obtain ⟨xs,row,len⟩ := v.values
  exact ⟨word.trans v.endAt,xs,⟨row.low,row.align,row.bound,
    TopBatch.output_after row.data row.align row.bound keep,row.entry⟩,len⟩

theorem Available.span (v : Available s a b n) (i : Nat) (hi : i < n) :
    TopHash.Span (w (TopBatch.read s (a+4*i))) 32 := by
  obtain ⟨xs,row,len⟩ := v.values
  have live : LiveAt (w a) (w (a+4*xs.length)) (w (a+4*i)) := by
    have := row.bound
    have := row.align
    unfold LiveAt
    rw [small (by omega : a+4*i ≤ 2^24),small row.bound]
    refine ⟨?_,by omega⟩
    constructor
    · rw [small (by omega : a ≤ 2^24),small (by omega)]; omega
    · rw [small row.bound,small (by omega)]; omega
    · rw [small (by omega)]; omega
  obtain ⟨z,mem,eq⟩ := row.ptr live
  rw [word_read] at eq
  rw [eq]
  obtain ⟨lo,upper,al⟩ := row.entry z mem
  exact ⟨by omega,upper,al⟩

/-- Retain only the 32-bit fields consulted from the installed heap.
END and the grandchildren's USED values come from later execution. -/
def HeaderWord (z : Nat) := Headers z ∨ z ∈
  [0x92080+16,0x92080+20,0x92080+52,0x92100+48,0x92100+112]

theorem header_words (init : LowerFrames.Ready l s t)
    (same : ∀ z, HeaderWord z → TopBatch.read u z = TopBatch.read t z) :
    Installed l u ∧ LeftStatic l u := by
  have v := left_static init
  exact ⟨(installed init).move (fun z ok => same z (.inl ok)),
    (same _ (.inr (by decide))).trans v.kids,
    (same _ (.inr (by decide))).trans v.parent,
    (same _ (.inr (by decide))).trans v.empty,
    (same _ (.inr (by decide))).trans v.first,
    (same _ (.inr (by decide))).trans v.last⟩

structure FourLists (d : RightSizes l) (sizes : Sizes l) (s : MachineState) : Prop where
  pc : s.pc = fullPC l
  ctrl : s.getReg .x3 = 0xb2000
  cursor : s.getReg .x4 = 0x920c0
  root : s.getReg .x6 = 0x92040
  mode : s.getReg .x7 ≠ 0
  ports : TopHash.Ports s
  right : TopBatch.read s (0x920c0+4) = rightBase l+32*d.stored
  left : TopBatch.read s (0x92080+4) = 0xc0000+32*cap l
  four : Available s (out4 l) (0x92100+52) sizes.four
  five : Available s (out5 l) (0x92100+116) sizes.five
  six : Available s (out6 l) (0x92180+52) d.six
  seven : Available s (out7 l) (0x92180+116) d.seven

variable {d : RightSizes l} {sizes : Sizes l}

theorem FourLists.inputs (v : FourLists d sizes u) (init : LowerFrames.Ready l s t)
    (same : ∀ z, HeaderWord z → TopBatch.read u z = TopBatch.read t z) :
    InputRight d u ∧ Waiting sizes u := by
  obtain ⟨r,a⟩ := header_words init same
  exact ⟨⟨r,v.pc,v.ctrl,v.cursor,v.root,v.mode,v.ports,v.right,v.six.endAt,v.seven.endAt,
    v.six.span,v.seven.span⟩,a,v.left,v.four.endAt,v.five.endAt,v.four.span,v.five.span⟩

theorem FourLists.finish (v : FourLists d sizes u) (init : LowerFrames.Ready l s t)
    (same : ∀ z, HeaderWord z → TopBatch.read u z = TopBatch.read t z)
    (links : ∀ {y vs}, Entered h l (rightLayout d) (radix l) sizes u y vs →
      Linked h p l (Sizes.layout sizes) (radix l) (survivors vs) y)
    (env : Environment l u) :
    ∃ y k, RingRows.Run h u y k ∧ k ≤ 2*cap l + slots u ∧ End p l u y := by
  obtain ⟨r,a⟩ := v.inputs init same
  exact r.finish a links env

#print axioms available
#print axioms Available.span
#print axioms FourLists.finish
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
