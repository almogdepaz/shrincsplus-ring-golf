import Uniform2754ChainThreeSlots

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). The three-grid brief **Witness**
(`docs/reduction/ThreeGridLeanPlan.md`, "Prefix comparisons") for
`docs/reduction/ThreeGridChanges.md` §5 "Inner witness on original passes" and
`docs/reduction/ThreeGridInner.md` "Exact test" and "A witness filter". The definitions
`projectView`, `projected` (Changes §3) and `Plan`, `innerOK`, `outerOK`, `directSlot`,
`schedule5` (Changes §5) are copied from the notes as written.

* Exact test (Inner): `originalIff`. An original slot succeeds if and only if its direct slot
  (visit or a ranked send) succeeds, or both children of the sibling are covered.
* Least inner witness: `pick v β dig x` is `none` when the direct slot succeeds, otherwise the
  least original label that covers child `β`. `Spec` gives the conditions of Inner items 1 and 2.
  `pickSpec`: every successful original slot meets `Spec` at `pick`. `specSound`: any `w` meeting
  `Spec` gives a successful original slot. `specUnique`: such a `w` equals `pick`. So the two
  alternatives are disjoint and the chosen witness is unique at a fixed draw.
* Physical cover: `planOf` is the canonical plan of a physical row and rank draw (with
  `β = bitAt (turnTape r) d`). `projCharts` are its projected charts (Changes §3).
  - `Holds.admits5`: every rank date before the aligned cut admits the `schedule5` demand.
  - `Holds.record5`: the rank record lies in `choices` for `schedule5`.
  - `Holds.innerSeed`: every physical seed satisfies `innerOK`.
  - `Holds.outer`: the projected charts satisfy `outerOK`.
  - `Holds.inRow5`: the physical bucket is contained in the pool with local support filtered by
    `projected = X ∧ innerOK` at the actual direction tape and rank schedule `schedule5`.
  This is one covering row at weight one, indexed by the plan.

Scope: §§5 and the Inner note. The §7 silent-exit credit (`silentSites`, `credit7` and the
same-site argument at `u = d+2`) and the §3 last credit are not in this module. The support filter
here takes the direction tape as a fixed parameter `T`. Its stability under terminal swaps belongs
to the Guide.restrict change of Pooled §1 step 1.

All hypotheses are `Holds` (a physical event) or plain range facts, so they are satisfiable
whenever the event is.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

namespace Project

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired
open Coins CarrierEvent CarrierEncode.OwnerCode
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

variable {b : ℕ}

/-- Changes §3: the pooled view. Covers becomes one outer-only flag on an original label. -/
def projectView (j : Fin 44) (T : Directions) (i : Fin (n+1))
    (d : ℕ) (v : View) : View :=
  ⟨v.visit,v.send,fun _ =>
    i ≠ 0 ∧ d < j.val ∧ ¬v.visit ∧ v.covers (!(bitAt T d))⟩

def projected (j : Fin 44) (T : Directions) (i : Fin (n+1))
    (X : Trace b) : Trace b := fun d => projectView j T i d.val (X d)

/-- Changes §5. -/
abbrev Plan (n : ℕ) (j : Fin 44) := Fin j.val → Option (Fin n)

def innerOK (W : Plan n j) (T : Directions) (i : Fin (n+1))
    (Y : Trace (alignedStart j)) : Prop :=
  ∀ d : Fin (alignedStart j), ∀ h : d.val < j.val, ∀ a : Fin n,
    W ⟨d.val,h⟩ = some a →
      (i = a.succ → (Y d).covers (bitAt T d.val)) ∧
      (0 < i → i < a.succ → ¬(Y d).covers (bitAt T d.val))

def outerOK (W : Plan n j) (X : Fin (n+1) → Trace (alignedStart j)) : Prop :=
  ∀ d : Fin (alignedStart j), ∀ h : d.val < j.val,
    (W ⟨d.val,h⟩).isSome = true → ∃ a : Fin n, (X a.succ d).covers true

def directSlot (v : Fin (n+1) → View) : Slot (n+1) :=
  ⟨∃ a : Fin n, (v a.succ).visit, Fin.cons False fun a => (v a.succ).send⟩

def schedule5 (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) (W : Plan n j)
    (X : Fin (n+1) → Trace (alignedStart j)) (t : ℕ) : Demand (n+1) :=
  if h : t < alignedStart j then
    let v := fun i => X i ⟨t,h⟩
    if l : t < j.val then
      if (W ⟨t,l⟩).isSome then .miss (directSlot v) else .pass (directSlot v)
    else if t = j.val then .miss (directSlot v)
    else if e = 0 ∨ t < j.val+e then .pass (restarted g v)
    else if t = j.val+e then .miss (restarted g v)
    else .skip
  else .skip

/-! ### The exact test and the least inner witness -/

variable {v : Fin (n+1) → View} {β : Bool} {dig : Fin (n+1) → ℕ} {x : ℕ}

/-- Inner "Exact test": `V ∨ S ∨ (I ∧ O)`. -/
theorem originalIff :
    (original v).success dig x ↔
      (directSlot v).success dig x ∨ ∀ c, ∃ i : Fin n, (v i.succ).covers c := by
  simp only [Slot.success,original,directSlot]
  constructor <;> rintro ((a|a)|a)
  exacts [.inl (.inl a),.inr a,.inl (.inr a),.inl (.inl a),.inr a,.inl (.inr a)]

theorem directOriginal (h : (directSlot v).success dig x) : (original v).success dig x :=
  originalIff.mpr (.inl h)

/-- The inner witnesses for child `β`. -/
def inner (v : Fin (n+1) → View) (β : Bool) : Finset (Fin n) :=
  univ.filter fun a => (v a.succ).covers β

/-- Inner items 1 and 2: `none` for a direct pass, else the least inner witness. -/
def pick (v : Fin (n+1) → View) (β : Bool) (dig : Fin (n+1) → ℕ) (x : ℕ) : Option (Fin n) :=
  if (directSlot v).success dig x then none
  else if h : (inner v β).Nonempty then some ((inner v β).min' h) else none

/-- The conditions a plan entry imposes at one original date. -/
def Spec (v : Fin (n+1) → View) (β : Bool) (dig : Fin (n+1) → ℕ) (x : ℕ) :
    Option (Fin n) → Prop
  | none => (directSlot v).success dig x
  | some a => ¬(directSlot v).success dig x ∧ (v a.succ).covers β ∧
      (∀ i : Fin n, i < a → ¬(v i.succ).covers β) ∧
      ∃ i : Fin n, ¬(v i.succ).visit ∧ (v i.succ).covers (!β)

theorem noVisit (h : ¬(directSlot v).success dig x) (i : Fin n) : ¬(v i.succ).visit :=
  fun m => h (.inl ⟨i,m⟩)

theorem pickSpec (ok : (original v).success dig x) : Spec v β dig x (pick v β dig x) := by
  unfold pick
  by_cases d : (directSlot v).success dig x
  · rw [if_pos d]; exact d
  rw [if_neg d]
  have all := (originalIff.mp ok).resolve_left d
  have ne : (inner v β).Nonempty := by
    obtain ⟨i,c⟩ := all β
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,c⟩⟩
  rw [dif_pos ne]
  refine ⟨d,(mem_filter.mp ((inner v β).min'_mem ne)).2,?_,?_⟩
  · intro i lt c
    exact absurd ((inner v β).min'_le i (mem_filter.mpr ⟨mem_univ _,c⟩)) (not_le.mpr lt)
  · obtain ⟨i,c⟩ := all (!β)
    exact ⟨i,noVisit d i,c⟩

theorem specSound {w : Option (Fin n)} (h : Spec v β dig x w) : (original v).success dig x := by
  cases w with
  | none => exact directOriginal h
  | some a =>
    obtain ⟨_,cin,_,i,_,cout⟩ := h
    refine originalIff.mpr (.inr fun c => ?_)
    cases β <;> cases c
    exacts [⟨a,cin⟩,⟨i,cout⟩,⟨i,cout⟩,⟨a,cin⟩]

theorem specUnique {w : Option (Fin n)} (h : Spec v β dig x w) : w = pick v β dig x := by
  cases w with
  | none => unfold pick; rw [if_pos (show (directSlot v).success dig x from h)]
  | some a =>
    obtain ⟨d,cin,least,_⟩ := h
    have ne : (inner v β).Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,cin⟩⟩
    unfold pick
    rw [if_neg d,dif_pos ne]
    congr 1
    apply le_antisymm
    · by_contra lt
      exact least _ (not_le.mp lt) (mem_filter.mp ((inner v β).min'_mem ne)).2
    · exact (inner v β).min'_le a (mem_filter.mpr ⟨mem_univ _,cin⟩)

/-- The pooled views keep visits and sends, so the direct and restart slots are unchanged. -/
theorem directProjected (T : Directions) (d : ℕ) :
    directSlot (fun i => projectView j T i d (v i)) = directSlot v := rfl

theorem restartedProjected (g : Fin 3 ↪ Fin n) (T : Directions) (d : ℕ) :
    restarted g (fun i => projectView j T i d (v i)) = restarted g v := rfl

#print axioms originalIff
#print axioms pickSpec
#print axioms specSound
#print axioms specUnique
#print axioms directProjected
#print axioms restartedProjected

/-! ### The canonical plan of a physical draw -/

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {B : Bucket (n+1)} {p : Atom n}

theorem jlt (j : Fin 44) : j.val < alignedStart j := by
  unfold alignedStart; omega

/-- The canonical plan of a physical row and rank draw. -/
def planOf (j : Fin 44) (k : Fin 3) (r : Ticket) (B : Bucket (n+1)) : Plan n j :=
  fun d => pick (fun i => observed k r (B i) d.val) (bitAt (turnTape r) d.val)
    (fun i => Event.digits (B i) d.val) (Event.digits r d.val)

def projCharts (j : Fin 44) (k : Fin 3) (r : Ticket) (B : Bucket (n+1)) :
    Fin (n+1) → Trace (alignedStart j) :=
  fun i => projected j (turnTape r) i (charts j k r B i)

theorem Holds.originalPass (h : Holds j s hj g k r B p) {t : ℕ} (lt : t < j.val) :
    (original (fun i => observed k r (B i) t)).success
      (fun i => Event.digits (B i) t) (Event.digits r t) := by
  have ht : t < alignedStart j := lt.trans (jlt j)
  have m := requests h t ht
  rw [h.scheduleEq t ht] at m
  simp only [schedule,dif_pos ht,if_pos lt,Demand.admits] at m
  exact m

theorem Holds.originalMiss (h : Holds j s hj g k r B p) :
    ¬(original (fun i => observed k r (B i) j.val)).success
      (fun i => Event.digits (B i) j.val) (Event.digits r j.val) := by
  have m := requests h j.val (jlt j)
  rw [h.scheduleEq j.val (jlt j)] at m
  simp only [schedule,dif_pos (jlt j),lt_irrefl,if_false,if_true,Demand.admits] at m
  exact m

theorem Holds.planSpec (h : Holds j s hj g k r B p) (d : Fin j.val) :
    Spec (fun i => observed k r (B i) d.val) (bitAt (turnTape r) d.val)
      (fun i => Event.digits (B i) d.val) (Event.digits r d.val) (planOf j k r B d) :=
  pickSpec (h.originalPass d.isLt)

/-- Every rank date before the aligned cut admits the `schedule5` demand. -/
theorem Holds.admits5 (h : Holds j s hj g k r B p) (t : ℕ) (ht : t < alignedStart j) :
    Demand.admits (fun i => Event.digits (B i) t) (Event.digits r t)
      (schedule5 j g p.1.val (planOf j k r B) (projCharts j k r B) t) := by
  have m := requests h t ht
  rw [h.scheduleEq t ht] at m
  unfold schedule5
  rw [dif_pos ht]
  unfold schedule at m
  rw [dif_pos ht] at m
  by_cases lt : t < j.val
  · rw [dif_pos lt]
    have sp := h.planSpec ⟨t,lt⟩
    revert sp
    generalize planOf j k r B ⟨t,lt⟩ = w
    intro sp
    cases w with
    | none => exact sp
    | some a => exact sp.1
  rw [dif_neg lt]
  rw [if_neg lt] at m
  by_cases eq : t = j.val
  · rw [if_pos eq]
    rw [if_pos eq] at m
    subst t
    exact fun d => m (directOriginal d)
  rw [if_neg eq]
  rw [if_neg eq] at m
  exact m

/-- The rank record lies in `choices` for `schedule5`. -/
theorem Holds.record5 (h : Holds j s hj g k r B p) (u : DrawRanks (n+1)) :
    (OwnerCode.quotients k (B,r),CarrierEncode.front (alignedStart j) (drawOf (B,r)) u) ∈
    OwnerCode.codes k {r.1.1} (OwnerCode.drawSet (choices (alignedStart j)
      (schedule5 j g p.1.val (planOf j k r B) (projCharts j k r B)))) :=
  OwnerCode.codesMem k (mem_singleton_self _) (choicesMem (aligned j) h.admits5 u)

theorem Holds.innerSeed (h : Holds j s hj g k r B p) (i : Fin (n+1)) :
    innerOK (planOf j k r B) (turnTape r) i (charts j k r B i) := by
  intro d l a e
  have sp := h.planSpec ⟨d.val,l⟩
  rw [e] at sp
  obtain ⟨_,cin,least,_⟩ := sp
  refine ⟨fun q => ?_,fun pos lt c => ?_⟩
  · subst q; exact cin
  · obtain ⟨i',rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp pos)
    exact least i' (Fin.succ_lt_succ_iff.mp lt) c

theorem Holds.outer (h : Holds j s hj g k r B p) :
    outerOK (planOf j k r B) (projCharts j k r B) := by
  intro d l some
  have sp := h.planSpec ⟨d.val,l⟩
  revert sp some
  generalize planOf j k r B ⟨d.val,l⟩ = w
  intro some sp
  cases w with
  | none => cases some
  | some a =>
    obtain ⟨_,_,_,i,nv,c⟩ := sp
    exact ⟨i,Fin.succ_ne_zero i,l,nv,c⟩

/-- The local support filter of Changes §5 at a fixed direction tape. -/
def localOK (j : Fin 44) (T : Directions) (W : Plan n j)
    (X : Fin (n+1) → Trace (alignedStart j)) (i : Fin (n+1)) (Y : Trace (alignedStart j)) :=
  projected j T i Y = X i ∧ innerOK W T i Y

/-- One covering row: the physical bucket lies in the `schedule5` pool with the §5 local
support filter, indexed by the canonical plan, with the outer test on the projected charts. -/
theorem Holds.inRow5 (h : Holds j s hj g k r B p) :
    outerOK (planOf j k r B) (projCharts j k r B) ∧
    (Project.guided k r.1.1 (schedule5 j g p.1.val (planOf j k r B) (projCharts j k r B))
      (fun i => (assign j s hj g k r.1.1 p (lights j k r B) i).restrict (safeCut hj) k r.1.1
        (localOK j (turnTape r) (planOf j k r B) (projCharts j k r B) i))).contains
      k (alignedStart j) B r := by
  refine ⟨h.outer,?_⟩
  have m := h.sliced (localOK j (turnTape r) (planOf j k r B) (projCharts j k r B))
    (fun i => ⟨rfl,h.innerSeed i⟩)
  exact ⟨h.record5,m.2.1,m.2.2⟩

#print axioms jlt
#print axioms Holds.originalPass
#print axioms Holds.originalMiss
#print axioms Holds.planSpec
#print axioms Holds.admits5
#print axioms Holds.record5
#print axioms Holds.innerSeed
#print axioms Holds.outer
#print axioms Holds.inRow5

end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
