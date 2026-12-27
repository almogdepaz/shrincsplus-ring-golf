import Uniform2752VisitHT3Open
import LeafRetainedReveal
import SignUpperSplitData

/-! Decode the HT3 digit vector and identify each in-bounds selection in
the successful cached opening. -/

namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (Leaf width Top2752)
open Uniform2752.Visit.HT3 (disclose3 Opened OpenScan open3 open3_index)
open Uniform2752.CountScreen (layer newNX unrank unrank_ok)
open Scan
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {s t : MachineState} {r i : Nat} {ds : List Nat} {lf : Leaf}

def digits (r : Nat) : List Nat := List.ofFn (unrank (layer 3) r)

structure Decoded (s : MachineState) (ds : List Nat) : Prop where
  length : ds.length = 22
  loaded : ∀ i < 22, (Reveal.digit s i).toNat = ds.getD i 0
  bound : ∀ i < 22, ds.getD i 0 < width i

theorem Decoded.of_output (out : UpperDecode.Output .three s r) (hr : r < newNX 3) :
    Decoded s (digits r) := by
  have len : (digits r).length = 22 := by rw [digits, List.length_ofFn]; rfl
  have get (i : Nat) (hi : i < 22) :
      (digits r).getD i 0 = unrank (layer 3) r ⟨i,hi⟩ := by
    rw [List.getD_eq_getElem _ _ (len.symm ▸ hi)]
    exact List.getElem_ofFn _
  refine ⟨len, ?_, ?_⟩
  · intro i hi
    rw [get i hi, Reveal.digit, Reveal.atN, Nat.mul_comm 8]
    exact out ⟨i,hi⟩
  · intro i hi
    rw [get i hi, show width i = _ from Top.width_eq ⟨i,hi⟩]
    exact (unrank_ok (by decide : 3 < 4) hr).1 _

theorem Decoded.keep (d : Decoded s ds) (frame : Reveal.Frame s t 0x70a80 0x70c90) :
    Decoded t ds := by
  refine ⟨d.length, ?_, d.bound⟩
  intro i hi
  rw [← d.loaded i hi, Reveal.digit, Reveal.digit, frame]
  left
  rw [Reveal.atN_nat (by omega)]
  omega

def Shape (lf : Leaf) : Prop := lf.length = 22 ∧
  ∀ i < 22, (lf.getD i []).length = width i ∧ Top.Small (lf.getD i [])

theorem Shape.cached {S : OpenScan} {a : Top2752 S.toScan} {sk : SecretKey} {h : Hash}
    {p : Uniform2752.Digest.Place} {o : Opened}
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) : Shape o.leaf := by
  obtain ⟨_,len,shaped⟩ := Top.cached_leaves S.toScan sk h cache
  obtain ⟨eq,lt,leaf⟩ := open3_index _ _ _ opened
  rw [leaf, ← eq, List.getD_eq_getElem _ _ (by omega)]
  exact shaped _ (List.getElem_mem _)

def step (ds : List Nat) (i : Nat) := width i - 1 - ds.getD i 0

theorem last_eq (i : Nat) : LeafMark.last i = width i - 1 := by
  unfold LeafMark.last width
  split <;> rfl

theorem Decoded.step_eq (d : Decoded s ds) (hi : i < 22) :
    Retained.selectedStep s i = step ds i := by
  rw [Retained.selectedStep, last_eq, d.loaded i hi, step]

theorem Decoded.valid (d : Decoded s ds) (hi : i < 22) :
    step ds i + ds.getD i 0 + 1 = width i := by
  have := d.bound i hi
  unfold step
  omega

theorem Decoded.size (d : Decoded s ds) (shape : Shape lf) :
    (disclose3 lf ds).length = 22 := by
  rw [disclose3, List.length_zipWith, List.length_range, shape.1, d.length]
  rfl

theorem Decoded.get (d : Decoded s ds) (shape : Shape lf) (hi : i < 22) :
    (disclose3 lf ds).getD i 0 = (lf.getD i []).getD (step ds i) 0 := by
  have h : i < (disclose3 lf ds).length := (d.size shape).symm ▸ hi
  unfold disclose3 at h ⊢
  rw [List.getD_eq_getElem _ _ h,
    List.getElem_zipWith, List.getElem_range, step, List.getD_eq_getElem ds _ (d.length.symm ▸ hi)]

theorem Decoded.small (d : Decoded s ds) (shape : Shape lf) (hi : i < 22) :
    ((disclose3 lf ds).getD i 0).toNat < 131 * 2^121 := by
  obtain ⟨len,small⟩ := shape.2 i hi
  have := d.valid hi
  rw [d.get shape hi, List.getD_eq_getElem _ _ (by omega)]
  exact small _ (List.getElem_mem _)

#print axioms Decoded.of_output
#print axioms Shape.cached
#print axioms Decoded.get
#print axioms Decoded.small
end Alias29.U2752.Signer.HT3Disclose
