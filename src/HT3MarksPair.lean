import HT3MarksPacket

/-! Match the actual absorbing pair loads to the previously completed
chain endpoints. Slot 12 has no right operand. -/

namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s t : MachineState} {d j k : Nat} {x : Node} {es : List Node}

def End (s : MachineState) (j : Nat) (x : Node) : Prop :=
  s.getMem (endpointAddr j) = nodeLo0 x ∧
  s.getMem (endpointAddr j + 8) = nodeLo1 x ∧
  s.getMem (endpointAddr j + 16) = BitVec.ofNat 64 (nodeHiBit x)

structure Ends (s : MachineState) (d : Nat) (es : List Node) : Prop where
  length : es.length = d
  get : ∀ j < d, End s j (es.getD j 0)

theorem Ends.keep (a : Ends s d es) (hd : d ≤ 22)
    (frame : ∀ p : Word, 0x6000 ≤ p.toNat → p.toNat < 0x6000 + 24*d →
      t.getMem p = s.getMem p) : Ends t d es := by
  refine ⟨a.length, ?_⟩
  intro j hj
  have b := endpoint_nat (show j < 22 by omega)
  rw [End, frame, frame, frame]
  · exact a.get j hj
  all_goals
    try simp only [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl,
      show (16 : Word).toNat = 16 from rfl]
    try rw [Nat.mod_eq_of_lt (by omega)]
    omega

private def readPair (es : List Node) (j : Nat) : Node × Node :=
  (es.getD j 0, if j = 12 then 0 else es.getD (j+1) 0)

private theorem pair_eq (i : Fin 9) (hk : k < 42) (es : List Node) :
    pair (13+i.val) k es = readPair es (Fold.firstIndex i k) := by
  have schedule : Top.visits i.val (41-k) = Fold.pick i k :=
    Top.visits_eq i ⟨41-k, by omega⟩
  have left : Fold.firstIndex i k =
      if Fold.pick i k < 7 then 2*Fold.pick i k else 13 + 2*(Fold.pick i k-7) := rfl
  rw [pair, if_neg (by omega), Nat.add_sub_cancel_left, Top.foldPair, schedule, readPair]
  rw [← left]
  simp only [(Fold.earlier i k).2.2]

private theorem following (a : End s (j+1) x) :
    s.getMem (endpointAddr j + 24) = nodeLo0 x ∧
    s.getMem (endpointAddr j + 32) = nodeLo1 x ∧
    s.getMem (endpointAddr j + 40) = BitVec.ofNat 64 (nodeHiBit x) := by
  have addr : endpointAddr (j+1) = endpointAddr j + 24 := by
    rw [endpointAddr,endpointAddr,Nat.mul_succ,← Nat.add_assoc,BitVec.ofNat_add]
    rfl
  rw [End,addr,BitVec.add_assoc,BitVec.add_assoc] at a
  exact a

private theorem of_load (load : Fold.Loaded s t j) (node : NodeRegs s .x13 .x14 .x15 x)
    (ends : Ends s d es) (left : j < d) (right : j ≠ 12 → j+1 < d) :
    Packet t x (readPair es j) := by
  obtain ⟨first,second,high⟩ := ends.get j left
  refine ⟨(load.regs _ (by decide)).trans node.1,
    (load.regs _ (by decide)).trans node.2.1,?_,load.left0.trans first,load.left1.trans second,
    ?_,?_⟩
  · rw [load.mask, Fold.combined, Fold.firstHigh, node.2.2, high, readPair, bits]
    by_cases pad : j = 12
    · rw [if_pos pad, if_pos pad]
      simp only [show BitVec.ofNat 64 (nodeHiBit 0) <<< (2 : Nat) = 0#64 by decide,
        BitVec.or_zero]
    · rw [if_neg pad, if_neg pad, (following (ends.get _ (right pad))).2.2]
  · rw [load.right0,readPair]
    by_cases pad : j = 12
    · rw [if_pos pad,if_pos pad]; rfl
    · rw [if_neg pad,if_neg pad,(following (ends.get _ (right pad))).1]
  · rw [load.right1,readPair]
    by_cases pad : j = 12
    · simp only [if_pos pad,show nodeLo1 0 = (0 : Word) by decide]
    · rw [if_neg pad,if_neg pad,(following (ends.get _ (right pad))).2.1]

theorem Packet.absorb (i : Fin 9) (hk : k < 42)
    (load : Fold.Loaded s t (Fold.firstIndex i k))
    (node : NodeRegs s .x13 .x14 .x15 x) (ends : Ends s (13+i.val) es) :
    Packet t x (pair (13+i.val) k es) := by
  rw [pair_eq i hk]
  exact of_load load node ends (Fold.earlier i k).1 (Fold.earlier i k).2.1

def Pad (s : MachineState) :=
  ∀ a ∈ [0x2020,0x2028,0x2030,0x2038], s.getMem a = 0

theorem Packet.plain (hd : d < 13) (node : NodeRegs s .x13 .x14 .x15 x) (pad : Pad s) :
    Packet s x (pair d k es) := by
  rw [pair, if_pos hd]
  refine ⟨node.1,node.2.1,?_,pad 0x2020 (by decide),pad 0x2028 (by decide),
    pad 0x2030 (by decide),pad 0x2038 (by decide)⟩
  rw [node.2.2, bits]
  change _ = _ ||| 0#64 ||| 0#64
  rw [BitVec.or_zero, BitVec.or_zero]

#print axioms Packet.absorb
#print axioms Packet.plain
end Alias29.U2752.Signer.HT3Marks
