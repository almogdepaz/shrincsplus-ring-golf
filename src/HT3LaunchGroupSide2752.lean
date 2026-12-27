import HT3LaunchGroupTip2752

/-! Return a first left record to STEP zero and descend right.
The pending label and the two live frame reads survive disjoint work. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp d l key : Word} {w ws : List Word} {j : Nat}

theorem siblings : ∀ i : Fin 412, let j := i.val
    addr (2*j) ^^^ 64 = addr (2*j+1) ∧ addr (2*j+1) ^^^ 64 = addr (2*j) := by
  decide +kernel

/-- The three reads needed after processing the right subtree. -/
structure Waiting (u : MachineState) (j : Nat) (l key : Word) : Prop where
  step : word u (addr j) 24 = 1
  start : word u (addr (2*j)) 0 = l
  label : TopSeek.label u l = key
  slot : slotOK l

def survives (ws : List Word) (j : Nat) (l d : Word) :=
  ∀ q ∈ [addr j + 24,addr (2*j),l + 24], 0x2060 ≤ q.toNat ∧ q.toNat < d.toNat ∧ q ∉ ws

theorem Waiting.move (a : Waiting u j l key) (b : Preserves u v ws d)
    (ok : survives ws j l d) : Waiting v j l key := by
  have same (q : Word) (hq : q ∈ [addr j + 24,addr (2*j),l + 24]) : v.getMem q = u.getMem q := by
    obtain ⟨lo,hi,ne⟩ := ok q hq
    exact b.keep q lo hi ne
  refine ⟨?_,?_,?_,a.slot⟩
  · change (extractWord32 (v.getMem (addr j + 24)) 0).zeroExtend 64 = _
    rw [same _ (by simp)]; exact a.step
  · rw [← first_eq,first,same _ (by simp)]
    exact (first_eq _ _).trans a.start
  · change (extractWord32 (v.getMem (l + 24)) 0).zeroExtend 64 = _
    rw [same _ (by simp)]
    exact a.label

theorem Waiting.descend (a : Waiting u j l key) (b : Kept u v) : Waiting v j l key := by
  have same (q : Word) : v.getMem q = u.getMem q := congrFun b.mem q
  refine ⟨?_,?_,?_,a.slot⟩
  · rw [word,same]; exact a.step
  · rw [word,same]; exact a.start
  · rw [TopSeek.label,word,same]; exact a.label

def across (w : List Word) (j : Nat) := (addr j + 24) :: w

def canCross (w : List Word) (j : Nat) :=
  untouched w (addr j + 24) ∧ openRow (across w j) j

structure Crossed (m : Mode) (s u v : MachineState) (w : List Word) (j : Nat) (l : Word) : Prop where
  next : Seeking m s v (across w j) (2*j+1)
  pending : Waiting v j l 0
  keep : ∀ q, q ≠ addr j + 24 → v.getMem q = u.getMem q
  trace : ∃ x, Steps m.image u 21 21 x ∧ AfterZero (addr j) u x ∧
    Steps m.image x 18 18 v ∧ Kept x v

theorem Crossed.preserves (a : Crossed m s u v w j l) (hi : j < 412) (d : Word) :
    Preserves u v [addr j + 24] d := by
  refine ⟨fun q _ _ ne => a.keep q (by simpa using ne),?_⟩
  intro q bank
  apply a.keep
  have lo := bank.1
  have e := Frames.addr_nat (j := j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  rintro rfl
  rw [BitVec.toNat_add_of_lt (by omega)] at lo
  omega

theorem Built.cross (a : Built m s t u w ws (2*j) l) (r : Loaded m h seed ra sp s)
    (label : TopSeek.label u l = 0) (ok : canCross (ws ++ w) j) :
    ∃ v, Steps m.image u 39 39 v ∧ Crossed m s u v (ws ++ w) j l := by
  obtain ⟨untouchedCur,room⟩ := ok
  have lo := room.1
  have hi := room.2.1
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := a.live.installed r a.link
  have par := frame_bounds (j := j) (by omega) (by omega)
  have child := frame_bounds (j := 2*j) (by omega) (by omega)
  have sibling := frame_bounds (j := 2*j+1) (by omega) (by omega)
  have parent : field u 20 = addr j := by rw [a.parent,Nat.mul_div_cancel_left _ (by decide)]
  have step : word u (addr j) 24 = 0 :=
    (live_word mem j 24 par.1.align untouchedCur).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback j (by omega) (by omega)).step)
  have c : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have sib : addr (2*j) ^^^ 64 = addr (2*j+1) := (siblings ⟨j,hi⟩).1
  obtain ⟨v,up,pc,z⟩ := c.zero_draw a.pc a.mode parent step
    (by rw [a.frame]; exact ⟨child.1.align,child.1.hi⟩) ⟨par.1.align,par.1.hi⟩
    (by rw [a.frame,sib]; exact ⟨sibling.1.align,sibling.1.hi⟩)
    (by rw [a.frame,a.start]; exact ⟨a.slot.2.2,(slot_span a.slot).hi⟩)
  have current := Frames.addr_nat (j := j) (by omega)
  have kid := Frames.addr_nat (j := 2*j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  have bound : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have link : 0xb2000 ∉ across (ws ++ w) j := by
    refine fun mem => ?_
    rcases List.mem_cons.mp mem with e|old
    · rw [← e] at bound
      change 0xb2000 = _ at bound
      omega
    · exact a.link old
  have here : Seeking m s v (across (ws ++ w) j) j :=
    ⟨pc,z.frame,z.mode,link,a.live.zero z par.1⟩
  obtain ⟨u',down,next,keep⟩ := here.down r room (side := 1) (by decide) z.step z.cursor
  have waiting : Waiting v j l 0 := by
    refine ⟨z.step,?_,?_,a.slot⟩
    · have ne : addr (2*j) ≠ addr j + 24 := by
        intro eq
        rw [eq] at kid
        omega
      rw [← first_eq,first,z.keep _ ne]
      exact (first_eq _ _).trans a.start
    · have low := a.slot.1
      have ne : l + 24 ≠ addr j + 24 := fun eq =>
        (show l ≠ addr j by intro bad; rw [bad] at low; omega) ((BitVec.add_left_inj _).mp eq)
      change (extractWord32 (v.getMem (l + 24)) 0).zeroExtend 64 = _
      rw [z.keep _ ne]; exact label
  exact ⟨u',up.trans down,next,waiting.descend keep,
    fun q ne => (congrFun keep.mem q).trans (z.keep q ne),v,up,z,down,keep⟩

#print axioms siblings
#print axioms Waiting.move
#print axioms Waiting.descend
#print axioms Crossed.preserves
#print axioms Built.cross
end Alias29.U2752.HT3.Launch.Group
