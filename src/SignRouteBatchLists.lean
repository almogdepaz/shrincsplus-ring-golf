import SignRouteBatchLoop
import OwnerLoopFull2752

/-! Connect the filtered pointer lists to the root scan. Trace the
allocation index of every reused and newly saved slot through the
instruction history, including changes to TWIN flags. -/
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
open TopBatch (Output survivors Items word_read)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)

variable {g : HT3.Loop.Layout} {p : Place} {l : Layer} {a b i j k m r c : Nat}
variable {xs ys : List Nat} {vs : Items}

structure Listed (s : MachineState) (a : Nat) (xs : List Nat) : Prop where
  low : 0xc0000 ≤ a
  align : a%4 = 0
  bound : a + 4*xs.length ≤ 2^24
  data : TopBatch.Output s a xs
  entry : ∀ y ∈ xs, Entry (w y)

theorem Listed.range (v : Listed s a xs) : Range (w a) (w (a+4*xs.length)) := by
  have := v.bound
  have := v.low
  have := v.align
  constructor <;> simp only [small (by omega : a ≤ 2^24),small v.bound] <;> omega

private theorem at_word (data : TopBatch.Output s a xs) (al : a%4 = 0) (pos : b%4 = 0)
    (lo : a ≤ b) (hi : b < a+4*xs.length) : TopBatch.read s b ∈ xs := by
  induction xs generalizing a with
  | nil => rw [List.length_nil] at hi; omega
  | cons y ys ih =>
    rw [List.length_cons] at hi
    obtain ⟨head,tail⟩ := data
    rcases lo.eq_or_lt with rfl|lt
    · rw [head]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih tail (by omega) (by omega) (by omega))

theorem Listed.ptr (v : Listed s a xs) (live : LiveAt (w a) (w (a+4*xs.length)) x) :
    ∃ y ∈ xs, TopCombine.read s x = w y := by
  obtain ⟨⟨lo,_,al⟩,hi⟩ := live
  rw [small (by have := v.bound; omega)] at lo
  rw [small v.bound] at hi
  exact ⟨_,at_word v.data v.align al lo hi,by simpa [w] using word_read s x.toNat⟩

/-- The exact allocation index stays below the live end of the
record array even when a label matches a reused entry. -/
def Allocated (g : HT3.Loop.Layout) (n : Nat) (vs : Items) :=
  ∀ z ∈ vs.map Prod.fst, ∃ k < n, z = g.a+32*k

theorem allocated {b : Word} {fuel : Nat} {us : Items}
    (tr : OwnerLoop.History h b r g a m n fuel s us t vs i c)
    (le : g.r ≤ n) (prev : Allocated g n us) : Allocated g (n+i) vs := by
  induction tr with
  | finish => exact prev
  | turn _ _ _ act _ _ _ _ ih =>
    apply ih le
    cases act with
    | @reuse u k _ _ lt _ _ =>
      intro z hz
      simp only [TopBatch.Next.extend,TopBatch.singleton,List.map_append,List.map_cons,
        List.map_nil,List.mem_append,List.mem_singleton] at hz
      exact hz.elim (prev z) (fun eq => ⟨k,lt.trans_le le,eq⟩)
    | _ => exact prev
  | @insert n _ _ _ _ blocks _ s u _ xs _ _ _ _ _ _ _ _ _ ih =>
    rw [show n+(blocks+1) = (n+1)+blocks by omega]
    apply ih (by omega)
    intro z hz
    rw [HT3.Loop.refresh_pointers,List.mem_append,List.mem_singleton] at hz
    rcases hz with old|new
    · obtain ⟨k,lt,eq⟩ := prev z old
      exact ⟨k,by omega,eq⟩
    · exact ⟨n,by omega,new⟩

theorem survivor_mem (mem : n ∈ survivors vs) : n ∈ vs.map Prod.fst := by
  induction vs with
  | nil => exact mem
  | cons pair xs ih =>
    obtain ⟨z,v⟩ := pair
    rw [survivors] at mem
    rw [List.map_cons,List.mem_cons]
    split at mem
    · exact (List.mem_cons.mp mem).imp id ih
    · exact .inr (ih mem)

theorem filtered {b : Word} (input : HT3.Loop.Input g a m s)
    (low : 0xc0000 ≤ g.a) (out : OwnerLoop.Batch h b r g a m s t vs i c) :
    Listed t g.d (survivors vs) := by
  have lim := g.array.2
  have slots := g.slots.2
  have len := (TopBatch.survivors_length vs).trans out.size
  refine ⟨by omega,g.array.1,by omega,out.output,?_⟩
  intro z mem
  obtain ⟨_,_,_,tr,_⟩ := out.trace
  obtain ⟨k,lt,rfl⟩ := allocated tr le_rfl (fun z h => by cases h) z (survivor_mem mem)
  have := out.count
  have := input.space
  have := input.aligned.2
  unfold Entry
  rw [small (by omega)]
  omega

#print axioms allocated
#print axioms filtered
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
