import HT3BeforeKeygen2752

/-! Live read state at the seek on frame 2. The input describes the
two completed arrays and alignment, with no condition on labels. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}

def step (s : MachineState) := read s 0x92098
def cur (s : MachineState) := read s 0x9209c

def Address (x : Nat) := 0x2060 ≤ x ∧ x%32=16 ∧ x ≤ 2^24

structure Arrays (s : MachineState) : Prop where
  a : Address (read s 0x92100)
  b : Address (read s 0x92140)
  c : Address (read s 0x9212c)
  d : Address (read s 0x9216c)
  total : (Before.total s).toNat ≤ 2984

structure Ready (s : MachineState) : Prop extends Arrays s where
  smallStep : step s ≤ 2984
  cursor : cur s = 0 ∨ (step s < 2984 ∧ Address (cur s))

theorem Arrays.move (h : Arrays s) (a : read t 0x92100 = read s 0x92100)
    (c : read t 0x9212c = read s 0x9212c) (b : read t 0x92140 = read s 0x92140)
    (d : read t 0x9216c = read s 0x9216c) : Arrays t :=
  ⟨a.symm ▸ h.a,b.symm ▸ h.b,c.symm ▸ h.c,d.symm ▸ h.d,
    by rw [Before.total,c,a,d,b]; exact h.total⟩

theorem Ready.right (h : Ready s) (mem : Before.Outside s t) : Ready t := by
  have keep (q : Nat) (ok : q ∈ [0x92100,0x92140,0x9212c,0x9216c,0x92098,0x9209c]) :
      read t q = read s q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    exact mem _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨h.toArrays.move (keep _ (by decide)) (keep _ (by decide)) (keep _ (by decide))
    (keep _ (by decide)),?_,?_⟩
  · rw [step,keep _ (by decide)]; exact h.smallStep
  · rw [cur,step,keep _ (by decide),keep _ (by decide)]; exact h.cursor

theorem Ready.move (h : Ready s) (e : TopSeek.Kept s t) : Ready t :=
  h.right (Before.keptOutside e)

def rank (s : MachineState) (z : Counts) := (2984 - step s) + (7183 - z.k)

def bump (z : Counts) (room : z.k < 7183) : Counts :=
  { z with k := z.k+1, left := room }

/-- Only STEP, CUR, END, the packet and the frame-2 record area
may change. In particular the right output list lies above this area. -/
def Mem (s t : MachineState) :=
  ∀ q, 0x2060 ≤ q → q%4=0 → q+4 ≤ 2^24 → q ≠ 0x92084 → q ≠ 0x92098 → q ≠ 0x9209c →
    (q < 0xc0000 ∨ 0x1303c0 ≤ q) → read t q = read s q

theorem Mem.arrays (h : Mem s t) (v : Arrays s) : Arrays t := by
  apply v.move <;> apply h <;> decide

theorem Mem.headers (h : Mem s t) (v : Before.Headers s) : Before.Headers t := by
  have ok : ∀ q ∈ Before.fixed, 0x2060 ≤ q ∧ q%4=0 ∧ q+4 ≤ 2^24 ∧
      q ≠ 0x92084 ∧ q ≠ 0x92098 ∧ q ≠ 0x9209c ∧ q < 0xc0000 := by decide
  apply v.move
  intro q mem
  obtain ⟨lo,al,hi,e,f,g,lt⟩ := ok q mem
  exact h q lo al hi e f g (.inl lt)

theorem Mem.next {z' : Counts} (h : Mem s t) (v : AtTwo s ra z n)
    (same4 : z'.a = z.a) (same5 : z'.b = z.b)
    (count : read t 0x92084 = 0xc0000+32*z'.k)
    (regs : ∀ r ∈ Before.stable, t.getReg r = s.getReg r)
    (link : t.getMem 0xb2000 = s.getMem 0xb2000)
    (frame : t.getReg .x4 = s.getReg .x4) (mode : t.getReg .x7 = s.getReg .x7) :
    AtTwo t ra z' n := by
  refine ⟨v.control.move regs link,h.headers v.headers,⟨count,?_,?_,?_,?_⟩,
    frame.trans v.frame,mode.trans v.mode,?_,⟨v.right.align,v.right.bound,?_⟩,v.size⟩
  · rw [same4]; exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans v.pending.used4
  · rw [same5]; exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans v.pending.used5
  · rw [same4]
    intro i lt
    have := z.four
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.pending.rows4 i lt
  · rw [same5]
    intro i lt
    have := z.five
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.pending.rows5 i lt
  · exact (h _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans v.used
  · intro i lt
    have := v.size
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact v.right.slots i lt

theorem written {x : Word} (v : AtTwo s ra z n) (a : Ready s) (e : TopSeek.Write s t x) :
    AtTwo t ra z n ∧ Arrays t ∧ step t = (extractWord32 x 0).toNat ∧
      cur t = (extractWord32 x 1).toNat := by
  have addr : TopSeek.stateAddr s = 0x92098 := by rw [TopSeek.stateAddr,v.frame]; rfl
  have keep (q : Nat) (al : q%4=0) (hi : q+4≤2^24) (ne : q ≠ 0x92098)
      (ne' : q ≠ 0x9209c) : read t q = read s q := by
    have diff : alignToDword (w q) ≠ TopSeek.stateAddr s := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [addr,alignToDword_toNat,small (by omega)] at this
      change _ = 0x92098 at this
      omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,e.keep _ diff]
  have mem : Mem s t := fun q _ al hi _ n m _ => keep q al hi n m
  have saved := e.stored
  rw [addr] at saved
  have regs : ∀ r ∈ Before.stable, r ∉ TopSeek.scratch := by decide
  refine ⟨mem.next v rfl rfl ((keep _ (by decide) (by decide) (by decide) (by decide)).trans
    v.pending.count) (fun r hr => e.regs r (regs r hr))
    (e.keep _ (by rw [addr]; decide)) e.frame (e.regs _ (by decide)),
    mem.arrays a.toArrays,?_,?_⟩
  · change (extractWord32 (t.getMem 0x92098) 0).toNat = _
    rw [saved]
  · change (extractWord32 (t.getMem 0x92098) 1).toNat = _
    rw [saved]

#print axioms Ready.right
#print axioms Mem.next
#print axioms written
end Alias29.U2752.HT3.PendingRead
