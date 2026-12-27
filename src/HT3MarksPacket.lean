import HT3DiscloseBank

/-! The packet passed by the HT3 signer to HASH. The plain path
uses four zero words in the positions used by the absorbing pair. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)

variable {s : MachineState} {f d k : Nat} {x : Node} {es : List Node}

def base (f d : Nat) := packHdr0 0 KIND_F_HT 3 f d 0 0

theorem header_eq (hf : f < 412) (hd : d < 22)
    (leaf : s.getReg .x4 = BitVec.ofNat 64 f) (digit : s.getReg .x9 = BitVec.ofNat 64 d) :
    LeafPoly.header s = base f d := by
  have lo : (BitVec.ofNat 64 f <<< (16 : Nat)) ||| BitVec.ofNat 64 0x3000 =
      BitVec.ofNat 64 (0x3000 + f*2^16) :=
    (BitVec.or_comm _ _).trans (bv_or_shift_eq_add (by decide) (by decide) (by omega))
  have hi : BitVec.ofNat 64 (0x3000 + f*2^16) ||| (BitVec.ofNat 64 d <<< (28 : Nat)) =
      BitVec.ofNat 64 (0x3000 + f*2^16 + d*2^28) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have eq : BitVec.ofNat 64 (0x3000 + f*2^16 + d*2^28) = base f d := by
    unfold base packHdr0
    apply congrArg (BitVec.ofNat 64)
    unfold KIND_F_HT
    omega
  rw [LeafPoly.header, leaf, digit]
  exact (congrArg (fun a => a ||| (BitVec.ofNat 64 d <<< (28 : Nat))) lo).trans (hi.trans eq)

def pair (d k : Nat) (es : List Node) : Node × Node :=
  if d < 13 then (0,0) else Top.foldPair es (d-13) (41-k)

def bits (x y z : Node) : Word :=
  BitVec.ofNat 64 (nodeHiBit x) ||| (BitVec.ofNat 64 (nodeHiBit y) <<< (1 : Nat)) |||
    (BitVec.ofNat 64 (nodeHiBit z) <<< (2 : Nat))

private theorem bits_eq (x y z : Node) :
    bits x y z = BitVec.ofNat 64 (hiMaskOf [x,y,z]) := by
  have hm : hiMaskOf [x,y,z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by
    simp [hiMaskOf]; ring
  rw [bits,hm]
  unfold nodeHiBit
  split <;> split <;> split <;> rfl

structure Packet (s : MachineState) (x : Node) (p : Node × Node) : Prop where
  lo : s.getReg .x13 = nodeLo0 x
  mid : s.getReg .x14 = nodeLo1 x
  high : s.getReg .x15 = bits x p.1 p.2
  left0 : s.getMem 0x2020 = nodeLo0 p.1
  left1 : s.getMem 0x2028 = nodeLo1 p.1
  right0 : s.getMem 0x2030 = nodeLo0 p.2
  right1 : s.getMem 0x2038 = nodeLo1 p.2

private theorem same_query {a b : Nat → Word} (same : ∀ j < 8, a j = b j) :
    mkQuery 1 le_rfl a = mkQuery 1 le_rfl b := by
  have eq : packWords (8*1) a = packWords (8*1) b := by
    apply BitVec.eq_of_toNat_eq
    rw [packWords_toNat,packWords_toNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [same i (Finset.mem_range.mp hi)]
  unfold mkQuery
  rw [eq]

private theorem plain_eq (f d k : Nat) (x : Node) :
    wireF 3 0 f d k x = wireFold 3 0 f d k x (0,0) := by
  apply same_query
  intro j hj
  interval_cases j
  · have eq : hiMaskOf [x,0,0] = hiMaskOf [x] := by
      simp [hiMaskOf, nodeHiBit]
    change packHdr0 0 KIND_F_HT 3 f d k (hiMaskOf [x]) =
      packHdr0 0 KIND_F_HT 3 f d k (hiMaskOf [x,0,0])
    rw [eq]
  all_goals rfl

private theorem packed {p : Node × Node} (a : Packet s x p)
    (hdr : s.getReg .x30 = base f d) (st : s.getReg .x29 = BitVec.ofNat 64 k)
    (hk : k < 128) :
    packet s 0 = packHdr0 0 KIND_F_HT 3 f d k (hiMaskOf [x,p.1,p.2]) := by
  have lim : hiMaskOf [x,p.1,p.2] < 2^24 := by
    have small : hiMaskOf [x,p.1,p.2] < 8 := by
      have eq : hiMaskOf [x,p.1,p.2] =
          nodeHiBit x + 2 * nodeHiBit p.1 + 4 * nodeHiBit p.2 := by simp [hiMaskOf]; ring
      rw [eq]
      have := nodeHiBit_lt2 x
      have := nodeHiBit_lt2 p.1
      have := nodeHiBit_lt2 p.2
      omega
    omega
  change (s.getReg .x15 <<< (40 : Nat)) ||| (s.getReg .x29 <<< (33 : Nat)) |||
    s.getReg .x30 = _
  rw [a.high, bits_eq, hdr, base, st, BitVec.or_comm _ (packHdr0 _ _ _ _ _ _ _),
    BitVec.or_comm _ (BitVec.ofNat 64 k <<< (33 : Nat)), ← BitVec.or_assoc,
    packHdr0_or_step _ _ _ _ _ hk, packHdr0_or_hiMask _ _ _ _ _ _ lim]

theorem Packet.query (a : Packet s x (pair d k es))
    (hdr : s.getReg .x30 = base f d) (st : s.getReg .x29 = BitVec.ofNat 64 k)
    (tree : s.getMem 0x2008 = 0) (hk : k < 128) :
    mkQuery 1 le_rfl (packet s) = Top.stepQuery f d k es x := by
  have eq : Top.stepQuery f d k es x = wireFold 3 0 f d k x (pair d k es) := by
    unfold Top.stepQuery pair
    split
    · exact plain_eq _ _ _ _
    · rfl
  rw [eq]
  apply same_query
  intro j hj
  interval_cases j
  · exact packed a hdr st hk
  · exact tree
  · exact a.lo
  · exact a.mid
  · exact a.left0
  · exact a.left1
  · exact a.right0
  · exact a.right1

#print axioms header_eq
#print axioms Packet.query
end Alias29.U2752.Signer.HT3Marks
