import Uniform2754StatusCleanTree
import Uniform2754StatusQueries
import HT3Launch2752
/-!
# Status §2.3, per-hash route: the first HT3 tip is clean

The clean twins of `HT3.Launch.follow`, `carry` and `keygen`. The first tip query is
`TopHash.packet (FirstEntry.words s)`, whose word zero is `0x3100 | …<<40 | …<<41 | …<<42`,
with low twelve bits 256. So it lies outside L, A and M.

`clean_keygen_loaded` gives the keygen run from its initial state to a `Loaded` state at the
first parent seek (the 380724 blocks of `HT3.Launch.keygen`), and that every query in it is clean.

Not on main, so not covered here: the traversal from the first parent seek to a verified tail.
`HT3.Launch.Middle` is only a hypothesis on main.

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Alias29.U2752.HT3.Launch.StatusClean
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open FirstEntry (words Back Parent Stored)
open LeafMark (Mode Runs triples)
open LeafAll (Returned Outcome Chain)
open Uniform2754.StatusPath
open Uniform2754.StatusPath.Mark (Off)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (header_outside)
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {m : Mode} {h : Hash} {s t : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem tip_low (a b c : Word) :
    ((0x3100 : Word) ||| (a <<< (40 : Nat)) ||| (b <<< (41 : Nat)) ||| (c <<< (42 : Nat))).toNat
      % 4096 = 256 := by
  have e : ((0x3100 : Word) ||| (a <<< (40 : Nat)) ||| (b <<< (41 : Nat)) |||
      (c <<< (42 : Nat))).setWidth 12 = (0x100 : BitVec 12) := by
    ext i hi
    interval_cases i <;> simp [BitVec.getElem_setWidth] <;> decide
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth] at this
  exact this

theorem tip_off (s : MachineState) : Off (TopHash.packet (words s)) := by
  apply header_outside
  right; right; left
  have w := _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses.HT3Words.packet_word
    (words s)
  have l := tip_low (s.getMem 0x80010) (s.getMem 0x80028) (s.getMem 0x80040)
  change _ % 2^64 = (0x3100 ||| (s.getMem 0x80010 <<< (40 : Nat)) |||
      (s.getMem 0x80028 <<< (41 : Nat)) ||| (s.getMem 0x80040 <<< (42 : Nat))).toNat at w
  omega

theorem clean_follow (m : Mode) (h : Hash) (pc : s.pc = LeafAll.caller m + 0x10) :
    ∃ t i j, Runs m h s t i j 1 ∧ Back (seek m) s t (answer h s) ⟨i,j,1,1⟩ ∧
      Clean m.image h Off s i := by
  have sim : ∃ i j, i ≤ 61149 ∧ j ≤ 61296 ∧
      SimRun m.image s (hQuery (TopHash.packet (words s))) i
        (fun u a cost => (u.pc = seek m + 0x238 ∧ Stored s u a) ∧ cost = ⟨i,j,1,1⟩) := by
    cases m with
    | keygen => exact FirstEntry.exact_run TopCall.keygen pc TopHash.keygen Frames.keygen_firstTip
    | sign => exact FirstEntry.exact_run TopCall.signer pc TopHash.signer Frames.signer_firstTip
  obtain ⟨i,j,hi,hj,run⟩ := sim
  obtain ⟨_, cr, _, _⟩ := clean_of_sim (h := h) (P := Off)
    (Post := fun u a => u.pc = seek m + 0x238 ∧ Stored s u a) (cost := ⟨i,j,1,1⟩) run
    (pathAll_hQuery _ (tip_off s))
  obtain ⟨u,path,here,stored⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩) (P := fun u a => u.pc = seek m + 0x238 ∧ Stored s u a) run h
  have ins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signer
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨t,k,steps,le,atSeek,done⟩ := FirstEntry.resume ins code
    (by cases m <;> rfl) here stored
  have cl := ((retarget cr.clean path).trans (CleanRuns.ordinary (h := h) (P := Off) steps)).clean
  refine ⟨t,i+k,j+k,LeafAll.join (m:=m) (h:=h) (a:=i) (b:=j) (c:=1) path
    (LeafAll.steps steps),⟨atSeek,⟨u,?_,done⟩,?_,?_,rfl,rfl⟩,cl⟩
  · exact stored
  · change i+k ≤ 61178
    omega
  · change j+k ≤ 61325
    omega

theorem clean_carry (d : Returned m h seed s t)
    (link : s.getReg .x1 = LeafAll.caller m + 0x10)
    (stack : s.getReg .x2 = sp) (saved : s.getMem 0xb2000 = ra)
    (index : s.getMem 0xb2008 = 0) :
    ∃ w i j, Runs m h t w i j 1 ∧ Loaded m h seed ra sp w ∧ Clean m.image h Off t i := by
  have pc : t.pc = LeafAll.caller m + 0x10 := by rw [d.pc,link]; cases m <;> rfl
  obtain ⟨w,i,j,r,⟨here,⟨u,record,done⟩,_,_,_,_⟩,cl⟩ := clean_follow m h pc
  obtain ⟨x,y,z,hx,hy,hz,same⟩ := payload_eq d index
  have key := (done.keep 0xb2000 (by decide) (by decide)).trans
    (record.link.trans (d.saved.1.trans saved))
  refine ⟨w,i,j,r,⟨here,done.stack.trans (record.stack.trans (d.stack.trans stack)),
    key,s,t,u,x,y,z,d,hx,hy,hz,same,?_,done⟩,cl⟩
  rw [← same]
  exact record

/-- The keygen image from its initial state to the first parent seek: the run of
`HT3.Launch.keygen`, with every query on h's path outside L, A and M. -/
theorem clean_keygen_loaded (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ w i j, Runs .keygen h s w i j 380724 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) w ∧
      Clean Keygen.Image2752.image h Off s i := by
  obtain ⟨u,v,entry,inv,out,saved,index,zero⟩ := TopCall.keygen_leaves sg vf sk
  obtain ⟨t,r,all⟩ := LeafAll.tree .keygen out.pc zero (out.seed inv.key) h
  have ct := Uniform2754.StatusPath.Mark.clean_tree (m := .keygen) out.pc zero
    (out.seed inv.key) h
  obtain ⟨w,i,j,path,done,cl⟩ :=
    clean_carry all out.ra ((out.regs _ (by decide)).trans inv.sp) saved index
  have c := (((CleanRuns.ordinary (h := h) (P := Off) entry).trans (retarget ct r)).trans
    (retarget cl path)).clean
  exact ⟨_,_,_,LeafAll.join (LeafAll.join (LeafAll.steps (m:=.keygen) entry) r) path,done,c⟩

#print axioms tip_off
#print axioms clean_follow
#print axioms clean_keygen_loaded

end Alias29.U2752.HT3.Launch.StatusClean
