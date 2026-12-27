import SignLoadSites2752
/-!
# The leaf and multiply-add loads of the sign image stay in the §2.1 frame

Part (6) of the referee's gap 2 (SignerVisit note §2.2): the 24 loads of `Signer.image` at
`[0x5e04, 0x621c)` (HT3 leaf groups, coefficients, chain, reply and end copy) read only §2.1
frame bytes. Hence they avoid (a) the saved link `[0xb2000, 0xb2008)`, (b) the S-only mark banks
`[0x830000, 0xe20dc0)` and `[0xe40000, 0xfbc370)`, (c) m at `[48, 80)` and (d) the sign ROM
`[0xff6000, 0x1000000)`.

* `InFrame a w`: the bytes `[a, a+w)` lie in one §2.1 interval: request and reply
  `[0x2000, 0x2060)`, group replies `[0x4000, 0x41a0)`, coefficients `[0x5000, 0x5258)`, column
  ends `[0x6000, 0x6210)`, or the common secret words `[16, 32)`.
* `frame_avoids`: `InFrame a w → Avoids a w`, with `Avoids` stating (a)–(d).
* `leafLoads`, `leaf_table` (`decide +kernel` over `sites`): the loads at PCs `≥ 0x5e04` are exactly
  these 24 (PC, base, offset, width).
* `LeafBase s pc`: the routine's state predicate on the base register at each load PC (a pointer
  range, as `Nat`).
  - `0x5ed0`: x28 ∈ group replies, `x28 + 4 ≤ 0x41a0`.
  - `0x5f4c`–`0x5f54`: x30 ∈ coefficients, `x30 + 24 ≤ 0x5258`.
  - `0x6044`–`0x6054`: x22 ∈ ends, `x22 + 24 ≤ 0x6210`.
  - `0x6068`–`0x6078`: x22 ∈ ends, `x22 + 48 ≤ 0x6210`.
  - `0x60b0`–`0x60b8`: x12 = `0x2040` (`LeafMark.Ports.output`).
  - `0x6100`–`0x6140`: x28 = `0x6000` (`LeafMark.Ready.ends`).
  - `0x5e48`, `0x5e50`: none (base x0).
* `leaf_load`: a load fetched at a PC in `[0x5e04, 0x621c)`, in a state satisfying `LeafBase` at
  that PC, has its access in the frame.

NAMED INPUT: `LeafBase` at each visit. `Ports` and `Ready` supply the x12 and x28 equalities. The
group-reply, coefficient and end-row pointer ranges are the routine's loop invariants. No lemma on
main states them at every visit.
-/
namespace Alias29.U2752.Signer.LoadSites
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 100000

def InFrame (a w : Nat) : Prop :=
  (0x2000 ≤ a ∧ a + w ≤ 0x2060) ∨ (0x4000 ≤ a ∧ a + w ≤ 0x41a0) ∨
  (0x5000 ≤ a ∧ a + w ≤ 0x5258) ∨ (0x6000 ≤ a ∧ a + w ≤ 0x6210) ∨ (16 ≤ a ∧ a + w ≤ 32)

/-- (a)–(d) of the referee's gap 2: the bytes `[a, a+w)` miss each excluded range. -/
def Avoids (a w : Nat) : Prop :=
  (a + w ≤ 0xb2000 ∨ 0xb2008 ≤ a) ∧
  (a + w ≤ 0x830000 ∨ 0xe20dc0 ≤ a) ∧ (a + w ≤ 0xe40000 ∨ 0xfbc370 ≤ a) ∧
  (a + w ≤ 48 ∨ 80 ≤ a) ∧ (a + w ≤ 0xff6000 ∨ 0x1000000 ≤ a)

theorem frame_avoids {a w : Nat} (h : InFrame a w) : Avoids a w := by
  unfold InFrame at h; unfold Avoids; omega

def leafLoads : List (Nat × Reg × Nat × Nat) := [
  (0x5e48, .x0, 16, 8), (0x5e50, .x0, 24, 8), (0x5ed0, .x28, 0, 4),
  (0x5f4c, .x30, 0, 8), (0x5f50, .x30, 8, 8), (0x5f54, .x30, 16, 8),
  (0x6044, .x22, 0, 8), (0x604c, .x22, 8, 8), (0x6054, .x22, 16, 8),
  (0x6068, .x22, 24, 8), (0x6070, .x22, 32, 8), (0x6078, .x22, 40, 8),
  (0x60b0, .x12, 0, 8), (0x60b4, .x12, 8, 8), (0x60b8, .x12, 16, 8),
  (0x6100, .x28, 456, 8), (0x6108, .x28, 464, 8), (0x6110, .x28, 472, 8),
  (0x6118, .x28, 480, 8), (0x6120, .x28, 488, 8), (0x6128, .x28, 496, 8),
  (0x6130, .x28, 504, 8), (0x6138, .x28, 512, 8), (0x6140, .x28, 520, 8)]

theorem leaf_table : ∀ e ∈ sites, 0x5e04 ≤ e.1 → (access e.2).map (·.2.2.2) = some false →
    ∃ l ∈ leafLoads, l.1 = e.1 ∧ access e.2 = some (l.2.1, BitVec.ofNat 12 l.2.2.1, l.2.2.2, false) := by
  decide +kernel

/-- The base-register predicate at each leaf load PC. -/
def LeafBase (s : MachineState) (pc : Nat) : Prop :=
  (pc = 0x5ed0 → 0x4000 ≤ (s.getReg .x28).toNat ∧ (s.getReg .x28).toNat + 4 ≤ 0x41a0) ∧
  (pc = 0x5f4c ∨ pc = 0x5f50 ∨ pc = 0x5f54 →
    0x5000 ≤ (s.getReg .x30).toNat ∧ (s.getReg .x30).toNat + 24 ≤ 0x5258) ∧
  (pc = 0x6044 ∨ pc = 0x604c ∨ pc = 0x6054 →
    0x6000 ≤ (s.getReg .x22).toNat ∧ (s.getReg .x22).toNat + 24 ≤ 0x6210) ∧
  (pc = 0x6068 ∨ pc = 0x6070 ∨ pc = 0x6078 →
    0x6000 ≤ (s.getReg .x22).toNat ∧ (s.getReg .x22).toNat + 48 ≤ 0x6210) ∧
  (0x60b0 ≤ pc ∧ pc ≤ 0x60b8 → (s.getReg .x12).toNat = 0x2040) ∧
  (0x6100 ≤ pc ∧ pc ≤ 0x6140 → (s.getReg .x28).toNat = 0x6000)

theorem addr_toNat (x : Word) (c : BitVec 12) (n : Nat) (hc : (signExtend12 c).toNat = n)
    (hx : x.toNat + n < 2^64) : (x + signExtend12 c).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt hx]

theorem se_all : ∀ n : Fin 2048, (signExtend12 (BitVec.ofNat 12 n.val)).toNat = n.val := by
  decide +kernel

theorem se_ofNat (n : Nat) (h : n < 2048) : (signExtend12 (BitVec.ofNat 12 n)).toNat = n :=
  se_all ⟨n, h⟩

theorem leaf_load {s : MachineState} {i : Instr} (lo : 0x5e04 ≤ s.pc.toNat)
    (hi : s.pc.toNat < 0x621c) (f : fetch image s = some (.base i)) (m : isMem i = true)
    (ld : (access i).map (·.2.2.2) = some false) (hb : LeafBase s s.pc.toNat) :
    ∃ a w, memAccess s i = some (a, w, false) ∧ InFrame a.toNat w := by
  have site := site_of_fetch (by omega) hi f m
  obtain ⟨l, hl, hpc, hacc⟩ := leaf_table _ site lo ld
  rw [access_eq, hacc]
  simp only [Option.map_some]
  refine ⟨_, _, rfl, ?_⟩
  simp only [leafLoads, List.mem_cons, List.mem_nil_iff, or_false] at hl
  have x0 : (s.getReg .x0).toNat = 0 := rfl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hpc ⊢ <;> rw [← hpc] at hb <;> simp [LeafBase] at hb <;>
    rw [addr_toNat _ _ _ (se_ofNat _ (by decide)) (by omega)] <;> unfold InFrame <;> omega

#print axioms frame_avoids
#print axioms leaf_table
#print axioms leaf_load
end Alias29.U2752.Signer.LoadSites
