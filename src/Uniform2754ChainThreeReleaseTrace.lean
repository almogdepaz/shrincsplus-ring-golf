import Uniform2754ChainThreeReleaseSites
import Uniform2754ChainRepairPhysicalTelescope
import Uniform2754ChainRepairPhysicalDiscount

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **ReleaseTrace**
(`docs/reduction/ThreeGridLeanPlan.md`; `docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §2
"Why the price can be used repeatedly", with the §1 table and "Terminal requests").

The account machine of `Uniform2754ChainRepairPhysicalFlow` is run with one extra tag
`o : Option ℕ`. It is `some rad` while the account is a gone account made by an off-center direct
exit of radius `rad`, and `none` otherwise (before any release, after a survivor, and after the word
starting at 32, which keep the old transition).
* `rprice o c b` is the revised price. On a tagged gone account `.gone d M` it is
  `releasePrice rad d M` (UnitReturn §1: `M/1024` unit, `M/512` double), or `M/2048` on a
  distant (lane D) appointment. Otherwise it is the old `price c b`.
* `Rvalid w s D o c`: the old `valid`, and a tagged gone account is a `Release` (ReleaseSites) on
  `D`. `Rready` asks this on every subset.
* Steps: `rstay` (idle carries the certificate), `rmark` (a mark pays `rprice` through `store` with
  `Release.nextMark` / `lateMark`), and `rrun` (a direct run pays `rprice` through the common alias,
  `Release.direct` / `far`, then `paidAt` and `afterRun`). An off-center exit installs a new
  `Release` at `s + finalBit` with the run's own radius (`leftRelease`), so the next payment uses
  the fixed release site and mass. `raction` and `rexecute` lift these to `Rready` and whole scripts
  (the analogue of `action` / `execute`).
* Terminal: `rdiscount` (the analogue of `discount`). The pending input is paid at
  `rprice o c (far c 36)`: `Release.input` (`releasePrice`) when not distant, and `Distant.input`
  with `Release.far` (`M/2048`) when distant.

* Rate telescope: `rreserve` is `reserve` at `rprice`. `rrepeatedLe` gives the §1 table
  (`rreturnRate`). After a tagged release it pays `1` on the centered and none lanes, `M/2048` on
  lane D, and `M/2^(releaseLag rad (s+4))` on A, B and C (`M/1024` unit, `M/512` double for
  `s ≤ 28`). Untagged runs keep `returnRate`, so survivors and the word at 32 are unchanged.
  `rrunRate` multiplies the run's own turn factor `2^-(finalBit-first)` once. `ridleLe`, `rmarkLe`
  (marks keep `markRate`, with its division by three on D), `rrunLe` and `roneLe` are the one-word
  steps. `rtelescope` is the trace inequality over `rscript` (the same `choose` decisions as
  `script`, with accounts at the revised price). It bounds the terminal reserve by the opening
  reserve times `rtraceRate`, the product of the revised rates.

Use: `rexecute` (with `rprogram` for `rscript`) gives `Rready` at 36, `rdiscount` pays the input
at `rprice`, and `rtelescope` bounds that reserve. All hypotheses are the old ones of `action`,
`execute`, `discount` and `telescope`, so they are jointly satisfiable exactly when the old ones
are.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {x : Ticket}

namespace Coins
open PhysicalRanks Paired
variable {D S : Finset Seed} {r : Run} {M : ℚ} {d rad : ℕ}

/-- `visitRun` from a release: the common alias pays `releasePrice`, or `M/2048` when late. -/
theorem Release.visitRun (u : Release w D d rad M) (lo : d ≤ s) (stop : s+4≤36) (v : r.valid)
    (toll : r.toll=1) (m : ∀ x∈D,Models (play x) w s r) (b : Bool)
    (late : b=true → d+12 ≤ s+r.first) :
    Credit.holds w (s+4) D
      (Credit.done s r (if b then M/2048 else releasePrice rad d M)) := by
  have nz : r≠.dark := by rintro rfl;contradiction
  obtain ⟨_,_,_⟩ := Run.span v nz
  apply Credit.afterRun v nz stop m
  apply paidAt m nz v (by omega)
  have eq (x) (hx : x∈D) (y) (hy : y∈D) :=
    (Reentry.contact (m x hx) toll).2.trans (Reentry.contact (m y hy) toll).2.symm
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact u.direct (Subset.refl _) (by omega) (by omega)
      (fun x hx => Or.inl (Reentry.contact (m x hx) toll).1) eq
  · simp only [↓reduceIte]
    exact u.far (Subset.refl _) (by omega) (by have := late rfl; omega) eq

#print axioms Release.visitRun

namespace Account
open Wide.Repair.Hybrid
variable {c : Account} {o : Option ℕ} {u : Visit} {R : Run}

/-- The revised price: a tagged gone account pays the release price. -/
def rprice (o : Option ℕ) (c : Account) (b : Bool) : ℚ :=
  match o, c with
  | some rad, .ordinary (.gone d M) => if b then M/2048 else releasePrice rad d M
  | _, _ => price c b

theorem rprice_gone (rad d : ℕ) (M : ℚ) (b : Bool) :
    rprice (some rad) (.ordinary (.gone d M)) b =
      if b then M/2048 else releasePrice rad d M := rfl

theorem rprice_eq (h : ∀ rad d M, o = some rad → c ≠ .ordinary (.gone d M)) (b : Bool) :
    rprice o c b = price c b := by
  unfold rprice
  split
  · next rad d M => exact absurd rfl (h rad d M rfl)
  · rfl

/-- Tagged validity: a tagged gone account is a release on `D`. -/
def Rvalid (w : Contacts.Path) (s : ℕ) (D : Finset Seed) (o : Option ℕ) (c : Account) :=
  c.valid w s D ∧ ∀ rad d M, o = some rad → c = .ordinary (.gone d M) → Release w D d rad M

def Rready (w : Contacts.Path) (s : ℕ) (D : Finset Seed) (o : Option ℕ) (c : Account) :=
  ∀ U ⊆ D, Rvalid w s U o c

/-- The tag after a direct run: off-center exits before 32 are tagged with their radius. -/
def runTag (s : ℕ) (r : Run) : Option ℕ :=
  if s = 32 ∨ (r.atSlot 3).live = true then none else some (Choice.plain r).radius

def Act.rtarget (s : ℕ) (o : Option ℕ) (c : Account) : Act → Option ℕ × Account
  | .idle => (o,c)
  | .direct r b => (runTag s r,.ordinary (Credit.done s r (rprice o c b)))
  | .ticket u b => (o,.marked u (rprice o c b))

theorem rstay (h : Rvalid w s D o c) (key : c.hot=false) : Rvalid w (s+4) D o c :=
  ⟨stay h.1 key,h.2⟩

theorem rmark (h : Rvalid w s D o c) (key : c.hot=false) (b : Bool) (ord : u.block=s)
    (far : b=true → distant (u.date+1+u.grade) c) (real : ∀ x∈D,u.holds (play x) w) :
    Rvalid w (s+4) D o (.marked u (rprice o c b)) := by
  refine ⟨?_,fun _ _ _ _ e => by cases e⟩
  rcases Classical.em (∃ rad d M, o = some rad ∧ c = .ordinary (.gone d M)) with g | g
  · obtain ⟨rad,d,M,rfl,rfl⟩ := g
    have rel := h.2 rad d M rfl rfl
    have lo : d ≤ s := h.1.1
    have ud : s ≤ u.date := by unfold Visit.date; omega
    refine ⟨by unfold Visit.date; omega,?_⟩
    rw [rprice_gone]
    refine store (s:=u.block) (d:=u.slot) u.small real ?_
    intro V k n _ sm sub e
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte]
      exact rel.nextMark (lo.trans ud) u.early sm sub e
    · simp only [↓reduceIte]
      have f : d+12 ≤ u.date+1+u.grade := far rfl
      exact rel.lateMark (i:=u.date) (by omega) u.early sm sub e
  · rw [rprice_eq (fun rad d M e q => g ⟨rad,d,M,e,q⟩)]
    exact mark h.1 key b ord far real

theorem rrun (h : Rvalid w s D o c) (key : c.hot=(R.atSlot 0).central)
    (stop : s+4≤36) (v : R.valid) (nz : R≠.dark)
    (m : ∀ x∈D,Models (play x) w s R) (b : Bool)
    (far : b=true → distant (s+R.first) c) :
    Rvalid w (s+4) D (runTag s R) (.ordinary (Credit.done s R (rprice o c b))) := by
  have toll (z : (R.atSlot 0).central=false) : R.toll=1 := by
    cases R <;> simp [Run.atSlot,Run.toll,Reentry.Event.central] at z nz ⊢
    split_ifs at z; simp at z; omega
  have hc : valid w (s+4) D (.ordinary (Credit.done s R (rprice o c b))) := by
    rcases Classical.em (∃ rad d M, o = some rad ∧ c = .ordinary (.gone d M)) with g | g
    · obtain ⟨rad,d,M,rfl,rfl⟩ := g
      have rel := h.2 rad d M rfl rfl
      have lo : d ≤ s := h.1.1
      apply afterDirect
      rw [rprice_gone]
      exact rel.visitRun lo stop v (toll key.symm) m b (fun e => far e)
    · rw [rprice_eq (fun rad d M e q => g ⟨rad,d,M,e,q⟩)]
      exact run h.1 key stop v nz m b far
  refine ⟨hc,?_⟩
  intro rad d M ho hg
  unfold runTag at ho
  split at ho
  · cases ho
  rename_i nt
  have live : ¬(R.atSlot 3).live = true := fun l => nt (Or.inr l)
  obtain rfl : (Choice.plain R).radius = rad := Option.some.inj ho
  have hd := hc
  unfold Credit.done at hg hd
  rw [if_neg live] at hg hd
  obtain ⟨rfl,rfl⟩ : s+R.finalBit = d ∧ directMass R (rprice o c b) = M := by
    cases hg; exact ⟨rfl,rfl⟩
  change s+R.finalBit ≤ s+4 ∧ Depart w D (s+R.finalBit) (directMass R (rprice o c b)) at hd
  exact leftRelease m nz v stop live hd.2.sparse

#print axioms rmark
#print axioms rrun

theorem raction {x : Act} (h : Rready w s D o c) (sm : s+4≤36) (e : x.allowed s c)
    (m : ∀ i∈D,x.real s (play i) w) :
    Rready w (s+4) D (x.rtarget s o c).1 (x.rtarget s o c).2 := by
  intro U sub
  cases x with
  | idle => exact rstay (h U sub) e
  | direct r b =>
    rw [Act.allowed] at e
    exact rrun (h U sub) e.1 sm e.2.1 e.2.2.1 (fun i hi => m i (sub hi)) b e.2.2.2
  | ticket u b =>
    rw [Act.allowed] at e
    exact rmark (h U sub) e.1 b e.2.1 e.2.2 (fun i hi => m i (sub hi))

def rprocess : ℕ → Option ℕ → Account → List Act → Option ℕ × Account
  | _,o,c,[] => (o,c)
  | s,o,c,x::xs => rprocess (s+4) (x.rtarget s o c).1 (x.rtarget s o c).2 xs

def rprogram : ℕ → Option ℕ → Account → List Act → Prop
  | s,_,_,[] => s=36
  | s,o,c,x::xs => s+4≤36 ∧ x.allowed s c ∧
      rprogram (s+4) (x.rtarget s o c).1 (x.rtarget s o c).2 xs

variable {xs : List Act}

theorem rexecute (h : Rready w s D o c) (plan : rprogram s o c xs)
    (m : ∀ i∈D,reads (play i) w s xs) :
    Rready w 36 D (rprocess s o c xs).1 (rprocess s o c xs).2 := by
  induction xs generalizing s o c with
  | nil =>
    rw [rprogram] at plan
    subst s
    exact h
  | cons x xs ih =>
    rw [rprogram] at plan
    exact ih (raction h plan.1 plan.2.1 (fun i hi => (m i hi).1)) plan.2.2
      (fun i hi => (m i hi).2)

#print axioms raction
#print axioms rexecute

/-- The terminal payment at the revised price (the analogue of `discount`). -/
theorem rdiscount (h : Rvalid w 36 D o c) (g : Status) (plain : g=.pending ∨ g=.centered)
    (start : ∀ x∈D,(play x).site 36=w.site 36 ↔ g.live=true)
    (key : g.live=c.hot) :
    ∃ W, Flex.Input play w D g W ∧ W (!g.live) ≤ rprice o c (far c 36) := by
  rcases Classical.em (∃ rad d M, o = some rad ∧ c = .ordinary (.gone d M)) with gn | gn
  · obtain ⟨rad,d,M,rfl,rfl⟩ := gn
    have rel := h.2 rad d M rfl rfl
    rcases plain with rfl|rfl
    swap
    · contradiction
    have st : ∀ x∈D,(play x).site 36≠w.site 36 :=
      fun x j q => Bool.false_ne_true ((start x j).mp q)
    rw [rprice_gone]
    cases bf : far (.ordinary (.gone d M)) 36 with
    | false =>
      exact ⟨_,rel.input st,le_of_eq (if_pos rfl)⟩
    | true =>
      have age : d+12 ≤ 36 := due bf
      have base : (D.card:ℚ) ≤ M := sparseCount rel.sparse
      refine ⟨_,Distant.input (M:=M/2048) ?_ base st,le_of_eq (if_pos rfl)⟩
      intro V t y low high sub dest
      exact rel.far sub high (by omega) (fun x hx z hz => (dest x hx).trans (dest z hz).symm)
  · rw [rprice_eq (fun rad d M e q => gn ⟨rad,d,M,e,q⟩)]
    exact discount h.1 g plain start key

#print axioms rdiscount

/-! ### The revised rate telescope -/

variable {N : ℕ} {p : Lane} {vs : List Visit}

/-- The reserve at the revised price. -/
def rreserve (N : ℕ) (o : Option ℕ) (c : Account) (s : ℕ) (p : Lane) : ℚ :=
  if p=.none then settle N c false else rprice o c (far c (earliest s p))

theorem rreserve_eq (h : ∀ rad d M, o = some rad → c ≠ .ordinary (.gone d M)) :
    rreserve N o c s p = reserve N c s p := by
  unfold rreserve reserve
  rw [rprice_eq h]

theorem rpriceNN (h : sound c) (b : Bool) : 0 ≤ rprice o c b := by
  rcases Classical.em (∃ rad d M, o = some rad ∧ c = .ordinary (.gone d M)) with g | g
  · obtain ⟨rad,d,M,rfl,rfl⟩ := g
    have m : 0 ≤ M := h false
    rw [rprice_gone]
    split
    · positivity
    · unfold releasePrice; positivity
  · rw [rprice_eq (fun rad d M e q => g ⟨rad,d,M,e,q⟩)]
    exact priceNN h b

theorem lagLe (rad d : ℕ) : releaseLag rad d ≤ 10 := by
  unfold releaseLag releaseGap; split <;> omega

theorem shiftLe {M : ℚ} (m : 0 ≤ M) {e f : ℕ} (h : e ≤ f) : M/2^f ≤ M/2^e :=
  div_le_div_of_nonneg_left m (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem farRelease {M : ℚ} (m : 0 ≤ M) (rad d : ℕ) : M/2048 ≤ releasePrice rad d M := by
  unfold releasePrice
  have := shiftLe m (show releaseLag rad d ≤ 11 by have := lagLe rad d; omega)
  norm_num at this ⊢
  exact this

theorem rpriceLe {i j : ℕ} (h : sound c) (a : i≤j) :
    rprice o c (far c j) ≤ rprice o c (far c i) := by
  rcases Classical.em (∃ rad d M, o = some rad ∧ c = .ordinary (.gone d M)) with g | g
  · obtain ⟨rad,d,M,rfl,rfl⟩ := g
    have m : 0 ≤ M := h false
    have rel : far (.ordinary (.gone d M)) i=true → far (.ordinary (.gone d M)) j=true := by
      unfold far
      intro e
      have x : distant i (.ordinary (.gone d M)) := of_decide_eq_true e
      exact decide_eq_true (show distant j (.ordinary (.gone d M)) from le_trans x a)
    rw [rprice_gone,rprice_gone]
    cases fi : far (.ordinary (.gone d M)) i
    · cases far (.ordinary (.gone d M)) j
      · exact le_rfl
      · exact farRelease m rad d
    · rw [rel fi]
  · rw [rprice_eq (fun rad d M e q => g ⟨rad,d,M,e,q⟩),
      rprice_eq (fun rad d M e q => g ⟨rad,d,M,e,q⟩)]
    exact priceLe h a

theorem rsolvent (h : sound c) (N s : ℕ) (p : Lane) : 0 ≤ rreserve N o c s p := by
  unfold rreserve
  split
  · simp only [settle,Bool.false_eq_true,if_false]
    split
    · exact Nat.cast_nonneg _
    exact h false
  exact rpriceNN h _

set_option linter.unnecessarySeqFocus false in
theorem ridleLe (h : sound c) (stop : s+4≤36) (a : Operation.idle.agrees p) :
    rreserve N o c (s+4) p ≤ rreserve N o c s (Operation.idle.advances (decide (s=32)) p) := by
  have ne : p≠.centered := fun e => Bool.false_ne_true (a.1.mpr e)
  cases p with
  | centered => contradiction
  | none => exact le_rfl
  | b =>
    by_cases j : s=32 <;> simp only [Operation.advances,j,decide_true,decide_false,if_true,
      Bool.false_eq_true,if_false,rreserve,reduceCtorEq] <;> apply rpriceLe h <;>
      simp only [earliest] <;> split_ifs <;> omega
  | _ => apply rpriceLe h <;> simp only [Operation.advances,earliest] <;> (try split_ifs) <;> omega

theorem rmarkLe (h : sound c) (eq : u.block=s) (vs : List Visit) :
    rreserve N ((choose s c .dark (u::vs)).rtarget s o c).1
      ((choose s c .dark (u::vs)).rtarget s o c).2 (s+4) p ≤
      rreserve N o c s ((view .dark (u::vs)).advances (decide (s=32)) p) * markRate u p := by
  change rreserve N o (.marked u (rprice o c (far c (u.date+1+u.grade)))) (s+4) p ≤ _
  rw [rreserve_eq (fun _ _ _ _ e => by cases e)]
  refine (markAfter (rpriceNN h _) eq).trans (mul_le_mul_of_nonneg_right ?_ (markRateNN _ _))
  simp only [view,if_true]
  split <;> simp only [Operation.advances,rreserve,reduceCtorEq,if_false] <;> apply rpriceLe h
  · simp [earliest,Visit.date,eq];omega
  rename_i no
  unfold Visit.now at no
  simp only [earliest,Visit.date,eq]
  split <;> omega

/-- The revised return factor (UnitReturn §1 table); the old one without a tag. -/
def rreturnRate (s : ℕ) : Option ℕ → Lane → ℚ
  | none,p => returnRate s p
  | some rad,p => if p=.centered ∨ p=.none then 1 else if p=.d then 1/2048
      else 1/(2:ℚ)^(releaseLag rad (s+4))

def rrunRate (s : ℕ) (r : Run) (p : Lane) : ℚ :=
  (1 / (2:ℚ)^(r.finalBit-r.first)) * rreturnRate s (runTag s r) p

theorem rreturnNN (s : ℕ) (t : Option ℕ) (p : Lane) : 0 ≤ rreturnRate s t p := by
  cases t with
  | none =>
    show 0 ≤ returnRate s p
    unfold returnRate
    have := factorNN p
    split <;> positivity
  | some rad =>
    show 0 ≤ (if p=.centered ∨ p=.none then 1 else if p=.d then 1/2048
      else 1/(2:ℚ)^(releaseLag rad (s+4)))
    split
    · norm_num
    split <;> positivity

theorem rrunRateNN (s : ℕ) (r : Run) (p : Lane) : 0 ≤ rrunRate s r p :=
  mul_nonneg (by positivity) (rreturnNN ..)

/-- `repeatedLe` for a tagged release: the lane prices of the §1 table. -/
theorem rrepeatedLe {M : ℚ} (m : 0 ≤ M) {d : ℕ} (l : d ≤ s+4) (v : p ≠ .centered) :
    rreserve N (some rad) (.ordinary (.gone d M)) (s+4) p ≤ M * rreturnRate s (some rad) p := by
  have lag : releaseLag rad (s+4) ≤ releaseLag rad d := by
    unfold releaseLag; omega
  cases p with
  | centered => exact absurd rfl v
  | none =>
    simp [rreserve,settle,fee,Credit.fee,rreturnRate]
  | d =>
    have age : far (.ordinary (.gone d M)) (earliest (s+4) .d)=true := by
      apply decide_eq_true
      simp only [distant,earliest]
      omega
    rw [rreserve,if_neg (by decide),age,rprice_gone,rreturnRate]
    simp only [↓reduceIte,reduceCtorEq,or_self]
    rw [mul_one_div]
  | _ =>
    rw [rreserve,if_neg (by decide),rprice_gone,rreturnRate]
    simp only [reduceCtorEq,or_self,↓reduceIte]
    rw [mul_one_div]
    have top : M/2^(releaseLag rad d) ≤ M/2^(releaseLag rad (s+4)) := shiftLe m lag
    split
    · exact (farRelease m rad d).trans top
    · exact top

theorem rrunAfter {M : ℚ} (m : 0 ≤ M) (v : r.valid) (k : r≠.dark)
    (eq : (r.atSlot 3).live=true ↔ p=.centered) :
    rreserve N (runTag s r) (.ordinary (Credit.done s r M)) (s+4) p ≤ M * rrunRate s r p := by
  by_cases t : s = 32 ∨ (r.atSlot 3).live = true
  · have e : runTag s r = none := if_pos t
    rw [rreserve_eq (by rw [e]; intro _ _ _ q; cases q),rrunRate,e]
    exact runAfter m v k eq
  · have e : runTag s r = some (Choice.plain r).radius := if_neg t
    have live : ¬(r.atSlot 3).live = true := fun l => t (Or.inr l)
    have nn : 0 ≤ directMass r M := by unfold directMass;positivity
    have l : s+r.finalBit ≤ s+4 := by have := Run.span v k;omega
    rw [rrunRate,e,Credit.done,if_neg live]
    refine (rrepeatedLe nn l (mt eq.mpr live)).trans (le_of_eq ?_)
    unfold directMass
    ring

theorem rrunLe (h : sound c) (v : r.valid) (k : r≠.dark)
    (a : (view r vs).agrees p) :
    rreserve N ((choose s c r vs).rtarget s o c).1 ((choose s c r vs).rtarget s o c).2 (s+4) p ≤
      rreserve N o c s ((view r vs).advances (decide (s=32)) p) * rrunRate s r p := by
  have f : (view r vs).finishes=(r.atSlot 3).live := by
    simp only [view,if_neg k]
    split_ifs <;> simp_all [Operation.finishes]
  simp only [choose,if_neg k,Act.rtarget]
  refine (rrunAfter (rpriceNN h _) v k (by rw [←f];exact a.1)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (rrunRateNN ..)
  simp only [view,if_neg k]
  split_ifs <;> simp only [Operation.advances,rreserve,reduceCtorEq,if_false] <;>
    apply rpriceLe h <;> simp [earliest]

def roneRate (s : ℕ) (r : Run) (vs : List Visit) (p : Lane) : ℚ :=
  if r=.dark then
    match vs with
    | [] => 1
    | u::_ => markRate u p
  else rrunRate s r p

theorem roneNN (s : ℕ) (r : Run) (vs : List Visit) (p : Lane) :
    0 ≤ roneRate s r vs p := by
  unfold roneRate
  split
  · cases vs
    · exact zero_le_one
    exact markRateNN ..
  exact rrunRateNN ..

theorem roneLe (h : sound c) (stop : s+4≤36)
    (ok : (choose s c r vs).allowed s c) (a : (view r vs).agrees p) :
    rreserve N ((choose s c r vs).rtarget s o c).1 ((choose s c r vs).rtarget s o c).2 (s+4) p ≤
      rreserve N o c s ((view r vs).advances (decide (s=32)) p) * roneRate s r vs p := by
  unfold roneRate
  split
  · subst r
    cases vs with
    | nil =>
      simp only [mul_one]
      exact ridleLe h stop a
    | cons u us =>
      simp only [choose,if_true,Act.allowed] at ok
      exact rmarkLe h ok.2.1 us
  rename_i k
  simp only [choose,if_neg k,Act.allowed] at ok
  exact rrunLe h ok.2.1 k a

theorem rstillSound (h : sound c) (a : Act) : sound (a.rtarget s o c).2 := by
  intro b
  cases a with
  | idle => exact h b
  | ticket u d =>
    change 0 ≤ u.fee _ b
    rw [markerLinear]
    exact mul_nonneg (rpriceNN h d) (markerNN u b)
  | direct r d =>
    have z := rpriceNN (o:=o) h d
    simp only [Act.rtarget,Credit.done]
    split <;> cases b <;> simp only [fee,Credit.fee,Bool.false_eq_true,if_false,if_true,
      directMass,again] <;> positivity

/-- The script with tags: the same choices as `script`, accounts at the revised price. -/
def rscript (g : ℕ) (i : Fin n) (m : ℕ → List (Fin 4)) (R : ℕ → Run) :
    Option ℕ → Account → List ℕ → Atlas (Fin n) → List Act
  | o,c,b::bs,x::xs =>
    let y := choose b c (R b) (readRow g b i (m b) x)
    y :: rscript g i m R (y.rtarget b o c).1 (y.rtarget b o c).2 bs xs
  | _,_,_,_ => []

def rtraceRate (g : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n) (i : Fin n) :
    List ℕ → Atlas (Fin n) → ℚ
  | b::bs,y::ys =>
    roneRate b (X i b) (readRow g b i (m b) y) (backward g m X z bs ys i) *
      rtraceRate g m X z i bs ys
  | _,_ => 1

variable {bs : List ℕ} {us : Atlas (Fin n)} {m : Masks} {g : ℕ} {X : Tracks n}
    {z : Lanes n} {i : Fin n}

theorem rtraceNN : 0 ≤ rtraceRate g m X z i bs us := by
  induction bs generalizing us with
  | nil => simp [rtraceRate]
  | cons b bs ih =>
    cases us with
    | nil => simp [rtraceRate]
    | cons y ys =>
      rw [rtraceRate]
      exact mul_nonneg (roneNN ..) (ih (us:=ys))

/-- The revised trace inequality: terminal reserve at the revised price, against the opening
reserve times the product of the revised rates (the analogue of `telescope`). -/
theorem rtelescope (h : sound c) (dates : calendar s bs) (ok : compatible g m X z bs us)
    (exec : rprogram s o c (rscript g i m (X i) o c bs us)) :
    rreserve N (rprocess s o c (rscript g i m (X i) o c bs us)).1
      (rprocess s o c (rscript g i m (X i) o c bs us)).2 36 (z i) ≤
      rreserve N o c s (backward g m X z bs us i) * rtraceRate g m X z i bs us := by
  induction bs generalizing s o c us with
  | nil =>
    rw [calendar] at dates
    subst s
    cases us <;> simp [rscript,rprocess,rtraceRate,backward]
  | cons b bs ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      obtain ⟨rfl,stop,next⟩ := dates
      rw [compatible] at ok
      rw [rscript,rprogram] at exec
      rw [rscript,rprocess,rtraceRate,←mul_assoc,backward]
      apply (ih (rstillSound h _) next ok.2 exec.2.2).trans
      exact mul_le_mul_of_nonneg_right (roneLe h stop exec.2.1 (ok.1 i)) rtraceNN

#print axioms rpriceLe
#print axioms ridleLe
#print axioms rmarkLe
#print axioms rrepeatedLe
#print axioms rrunAfter
#print axioms rrunLe
#print axioms roneLe
#print axioms rtelescope

end Account
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
