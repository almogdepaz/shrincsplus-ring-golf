import Uniform2754StatusCleanAll
import Uniform2754StatusSplit
import LeafTreeCall
/-!
# Status §2.3, per-hash route: the HT3 leaf tree is clean

`Clean im h P s k`: every query on h's path through the first k steps from s satisfies P.
`retarget` turns `Clean` and the per-hash equation `Runs` of an existing segment into `CleanRuns`
to that segment's own end state. So each clean twin reuses the end state, and all its carried
facts, from the original theorem.

Sites: the group PRF calls (`TreeLeaf.queries`, word zero `packHdr0 1 ..`, low byte 1) and the
chains of `clean_all`. Everything else in the leaf tree is ordinary instructions.
`clean_keygen_tree` covers the actual keygen image from its initial state through
`LeafAll.keygen` (29215308 steps).

KeyEvidence is still needed for the `floor` field and for `certificate_of_paths`. This route
replaces M1–M3 only for the `pk` field (`htree`).
-/
set_option autoImplicit false

namespace Uniform2754.StatusPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

/-- The first `k` steps from `s` are clean on `h`. A structure, so that no `whnf` of a goal with
a literal step count unfolds `execute`. -/
structure Clean (im : Image) (h : Hash) (P : Query → Prop) (s : MachineState) (k : Nat) : Prop where
  path : PathAll h P (Riscv.execute im k s)

variable {im : Image} {h : Hash} {P : Query → Prop} {s t u : MachineState} {k a b c d : Nat}

theorem CleanRuns.clean (r : CleanRuns im h P s t k) : Clean im h P s k := by
  have := r 0 (by rw [show Riscv.execute im 0 t = pure _ from rfl]; trivial)
  rw [Nat.zero_add] at this
  exact ⟨this⟩

theorem retarget (hc : Clean im h P s k)
    (run : ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+k) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge c d) :
    CleanRuns im h P s t k := by
  intro fuel more
  rw [Nat.add_comm]
  apply path_split k s fuel hc.path
  intro u _ e2
  have r0 := run 0
  rw [Nat.zero_add] at r0
  rw [r0, evaluated_execute_zero] at e2
  change t = u at e2
  subst e2
  exact more

theorem Clean.seq (hs : Clean im h P s a)
    (run : ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+a) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge c d)
    (ht : Clean im h P t b) : Clean im h P s (b + a) :=
  ⟨retarget hs run b ht.path⟩

theorem Clean.steps (r : Steps im s a c t) (ht : Clean im h P t b) : Clean im h P s (b + a) :=
  ⟨CleanRuns.ordinary r b ht.path⟩

theorem pathAll_hQuery (q : Query) (hq : P q) :
    PathAll h P (ShrincsGolfCandidate.S2795.Scheme.hQuery q) := by
  rw [← bind_pure (ShrincsGolfCandidate.S2795.Scheme.hQuery q)]
  exact ⟨hq, trivial⟩

theorem pathAll_seqM {α : Type} (f : Nat → OracleComp HashSpec α)
    (hf : ∀ i, PathAll h P (f i)) : ∀ n i, PathAll h P (Alias29.Images.FieldTree.seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; trivial
  | succ n ih =>
    intro i
    rw [Alias29.Images.FieldTree.seqM, pathAll_bind]
    refine ⟨hf i, ?_⟩
    rw [pathAll_bind]
    exact ⟨ih _, trivial⟩

end Uniform2754.StatusPath

namespace Uniform2754.StatusPath.Mark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LeafMark
open Alias29.U2752.LeafAll
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses
  (header_outside addr_mkQuery_one)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

variable {m : Mode} {s t : MachineState} {g j : Nat}

theorem low_byte (w : ℕ → BitVec 64) (hb : 1 ≤ 1) (hw : (w 0).toNat % 256 = 1) :
    Off (ShrincsGolfCandidate.S2795.Wire.mkQuery 1 hb w) := by
  apply header_outside
  left
  have e := addr_mkQuery_one hb w
  omega

theorem prf_off (layer tree grp call : Nat) (seed : BitVec 128) :
    Off (Alias29.Images.FieldTree.wirePrfHt layer tree grp call seed) := by
  unfold Alias29.Images.FieldTree.wirePrfHt Alias29.Images.FieldTree.wirePrf
  apply low_byte
  simp only [if_pos, Alias29.Images.FieldTree.packHdr0, BitVec.toNat_ofNat,
    Alias29.Images.FieldTree.TAG_PRF, Bool.false_eq_true, if_false]
  omega

theorem prf_clean (seed : BitVec 128) (g : Nat) (h : Hash) :
    PathAll h Off (Alias29.U2752.TreeLeaf.queries seed g) :=
  pathAll_seqM _ (fun i => pathAll_hQuery _ (prf_off _ _ _ _ _)) _ _

/-- One leaf: setup, the 22 clean chains, and the export. -/
theorem clean_leaf (e : Entry m s g j) (hj : j < Alias29.U2752.LeafMark.size g) (h : Hash) :
    Clean m.image h Off s (leafSteps m g j) := by
  have hf : 12*g+j < 412 := by unfold Alias29.U2752.LeafMark.size at hj; omega
  obtain ⟨u, seed, pc, digit, ends, ptr, regs, mem⟩ := leaf_start m e.pc e.leaf
  have first : AtChain m u (12*g+j) (digits g) 0 := by
    refine ⟨pc, ⟨?_,?_,?_,?_,?_⟩, ?_, ends, digit, ptr⟩
    · exact (regs _ (by cases m <;> decide)).trans e.ports.mode
    · exact (regs _ (by cases m <;> decide)).trans e.ports.input
    · exact (regs _ (by cases m <;> decide)).trans e.ports.len
    · exact (regs _ (by cases m <;> decide)).trans e.ports.output
    · exact (regs _ (by cases m <;> decide)).trans e.ports.radix
    · exact (regs _ (by cases m <;> decide)).trans e.top
  obtain ⟨v', cl, _⟩ := clean_all first hf (digit_range g).1 (digit_range g).2 h
  obtain ⟨v, loops, path, exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by cases m <;> decide) (by decide)
  obtain ⟨t, finish, _⟩ := dispatch (m := m) exit.pc exit.ends hj
    ((kept _ (by decide)).trans e.dst) ((kept _ (by decide)).trans e.leaf)
    ((kept _ (by decide)).trans e.count) ((kept _ (by decide)).trans e.offset)
  have all := ((CleanRuns.ordinary (h := h) (P := Off) seed).trans
    (retarget cl.clean loops)).trans (CleanRuns.ordinary finish)
  exact all.clean

/-- The clean twin of `LeafAll.leaves`. -/
theorem clean_leaves (n : Nat) (cur : Entry m s g j) (stop : j+(n+1) = Alias29.U2752.LeafMark.size g) (h : Hash) :
    Clean m.image h Off s (ordinarySteps m g * (n+1) + extra g) := by
  induction n generalizing s j with
  | zero =>
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost, if_neg (show ¬j+1 < Alias29.U2752.LeafMark.size g by omega), extra]
      split <;> rfl
    have e : ordinarySteps m g * (0+1) + extra g = leafSteps m g j := by
      rw [leafSteps, tailCost, ordinarySteps, Nat.mul_one]
      exact (Nat.add_assoc _ _ _)
    rw [e]
    exact clean_leaf cur (by omega) h
  | succ n ih =>
    have more : j+1 < Alias29.U2752.LeafMark.size g := by omega
    obtain ⟨u, first, q⟩ := run cur (by omega) h
    have tail := ih (q.next_leaf more) (by omega)
    have all := (clean_leaf cur (by omega) h).seq first tail
    have a : leafSteps m g j = ordinarySteps m g := by rw [leafSteps, exitCost, if_pos more]; rfl
    rw [a] at all
    rw [show ordinarySteps m g * (n+1+1) + extra g =
      ordinarySteps m g * (n+1) + extra g + ordinarySteps m g by rw [Nat.mul_succ]; omega]
    exact all

/-- The clean twin of `LeafAll.group`: conversion, then every leaf of the group. -/
theorem clean_group (entry : CoeffEntry m s g) (hg : g < 35) (h : Hash) :
    Clean m.image h Off s (groupSteps m g) := by
  obtain ⟨u, setup, q⟩ := convert entry
  have pos : 0 < Alias29.U2752.LeafMark.size g := by unfold Alias29.U2752.LeafMark.size; omega
  have count : Alias29.U2752.LeafMark.size g - 1 + 1 = Alias29.U2752.LeafMark.size g := by omega
  have path := clean_leaves (Alias29.U2752.LeafMark.size g - 1) q.first (by omega) h
  rw [count] at path
  have all := Clean.steps setup path
  unfold groupSteps
  rw [Nat.add_comm]
  exact all

/-- The clean twin of `LeafTreeRun.part`: the group PRF, then the group. -/
theorem clean_part (ready : Alias29.U2752.TreeLeaf.Ready (prologue m) s g) (hg : g < 35)
    {seed : BitVec 128} (sk : Alias29.U2752.TreeLeaf.Seed s seed) (h : Hash) :
    Clean m.image h Off s (partSteps m g) := by
  obtain ⟨u', cr, _, post'⟩ := clean_of_sim (h := h) (P := Off)
    (Post := fun t a => Alias29.U2752.TreeLeaf.Coefficients (prologue m) t g a ∧
      Alias29.U2752.TreeLeaf.Preserved s t g) (cost := Alias29.U2752.TreeLeaf.groupCost g)
    ((Alias29.U2752.TreeLeaf.run_group (prf_at m) ready hg sk).conseq le_rfl
      (fun _ _ _ r _ => ⟨⟨r.1,r.2.1⟩,r.2.2⟩)) (prf_clean seed g h)
  obtain ⟨u, prf, entry, _⟩ := Alias29.U2752.TreeLeaf.run_group_fixed (prf_at m) ready hg sk h
  have rest := clean_group (CoeffEntry.of_prf entry) hg h
  have tot : Clean _ h Off s _ := ⟨(retarget cr.clean prf) _ rest.path⟩
  unfold partSteps
  rw [Nat.add_comm]
  exact tot

theorem clean_groups {seed : BitVec 128} (ready : Alias29.U2752.TreeLeaf.Ready (prologue m) s g)
    (sk : Alias29.U2752.TreeLeaf.Seed s seed) (h : Hash) (n : Nat) (stop : g+n = 34) :
    Clean m.image h Off s (Fold.total (partSteps m) g (n+1)) := by
  induction n generalizing s g with
  | zero =>
    rw [Nat.add_zero] at stop
    subst g
    rw [Fold.total, Fold.total, Nat.add_zero]
    exact clean_part ready (by decide) sk h
  | succ n ih =>
    have more : g < 34 := by omega
    obtain ⟨_, v, q⟩ := part ready (by omega) sk h
    obtain ⟨r, k⟩ := q.next more
    have all := (clean_part ready (by omega) sk h).seq q.trace (ih r k (by omega))
    rw [Fold.total, Nat.add_comm]
    exact all

/-- The clean twin of `LeafTreeRun.tree`: all 447 PRF calls and 412 leaves. -/
theorem clean_tree {seed : BitVec 128} (pc : s.pc = prologue m) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) (h : Hash) :
    Clean m.image h Off s (treeSteps m) := by
  obtain ⟨u, setup, ready, _, mem⟩ := Alias29.U2752.TreeLeaf.start (prf_at m) pc index
  have sk : Alias29.U2752.TreeLeaf.Seed u seed := Alias29.U2752.TreeLeaf.Seed.of_words
    (by rw [mem _ (by decide), mem _ (by decide), key])
  have all := Clean.steps setup (clean_groups ready sk h 34 (Nat.zero_add 34))
  have p := (tree_prices m).1
  rw [show (35:ℕ) = 34+1 from rfl] at p
  have e : Fold.total (partSteps m) 0 (34+1) + 7 = treeSteps m := by
    rw [Nat.add_comm]; exact p
  rw [e] at all
  exact all

/-- The actual keygen image, from its initial state through the HT3 leaf tree and the return
to the caller (`LeafAll.keygen`): every query is outside L, A and M. -/
theorem clean_keygen_tree (sg vf : Image) (sk : SecretKey) (h : Hash) :
    Clean Alias29.U2752.Keygen.Image2752.image h Off
      (initialState (Alias29.U2752.submission Alias29.U2752.Keygen.Image2752.image sg vf) .keygen sk) 29215308 := by
  obtain ⟨_,v,first,inv,out,_,_,zero⟩ := Alias29.U2752.TopCall.keygen_leaves sg vf sk
  obtain ⟨w,all,done⟩ := tree .keygen out.pc zero (out.seed inv.key) h
  have ct := clean_tree (m := .keygen) out.pc zero (out.seed inv.key) h
  have pc : w.pc = caller .keygen + 0x10 := by rw [done.pc, out.ra]; rfl
  obtain ⟨z, fin, _⟩ := Alias29.U2752.TopCall.keygen.ports pc
  have r := ((CleanRuns.ordinary (h := h) (P := Off) first).trans (retarget ct all)).trans
    (CleanRuns.ordinary fin)
  exact r.clean

#print axioms prf_off
#print axioms clean_leaf
#print axioms clean_part
#print axioms clean_tree
#print axioms clean_keygen_tree

end Uniform2754.StatusPath.Mark
