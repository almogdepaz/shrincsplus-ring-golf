import WarmBookCoverage2752
import WarmRegistry2752
import WarmPolicy2752

namespace WarmBatches2752
open WarmCoverage2752 WarmBookCoverage2752 WarmRegistry2752 WarmSource2752
open WarmBanks2752 WarmFee2752 WarmChain2752 WarmRaw2752
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option Elab.async false

def scheduled (q : Nat) (b : Batch) :=
  let fs := WarmSlot2752.menu b.slot b.far (WarmPolicy2752.policy q b.slot)
  let D := b.pass.degree
  let z := scan D fs b.pass.plan
  decide ((b.slot,b.far) ∈ WarmMenuFields2752.slots ∧
    12 ≤ b.pass.x.pad ∧ b.pass.x.pad ≤ 194) &&
    z.2 && b.caps.all fun r => decide (r ≤ 512) && WarmSweep2752.request fs z.1 r D

def available (q D j : Nat) (far : Bool) (y : Mode) (bs : List Batch) :=
  bs.flatMap fun b =>
    if b.slot == j && b.far == far && decide (D ≤ b.pass.degree) &&
       WarmShare2752.same b.pass.x y (WarmSlot2752.menu j far (WarmPolicy2752.policy q j))
    then b.caps else []

def hits (rs : List Nat) (r : Nat) := r == 0 || rs.contains r

def required (x : Input) :=
  let bs := batches x.q
  let f := fun j far => available x.q (degree x) j far ⟨pad x 170,false⟩ bs
  let g := fun j fresh => available x.q (degree x) j false ⟨pad x 104,fresh⟩ bs
  ((List.range 4).all fun j => [false,true].all fun far =>
     let rs := f j far
     (List.range (x.q+1)).all fun k => hits rs (WarmCaps2752.start x.word x.q j k far)) &&
  ([5,6,7].all fun j => hits (f j false) (WarmCaps2752.invoice x.word x.q (j+25) x.q)) &&
  ([8,9,10,11].all fun j => hits (g j true) (WarmCaps2752.invoice x.word x.q (j+25) x.q)) &&
  ([8,9,10].all fun j => hits (g j false) (WarmCaps2752.invoice x.word x.q (j+25) x.q)) &&
  ([10,11].all fun j => (indices 4).all fun n =>
    hits (g j true) (WarmCaps2752.invoice x.word x.q (j+25) n))

def certified (D : Nat) (s : Slot) (y : Mode) (p : Pass) :=
  common s y p && sufficient (max D p.degree) (fees s) p.plan s.root

theorem lookup_sound (q D : Nat) (s : Slot) (y : Mode) (bs : List Batch)
    (hp : s.policy = WarmPolicy2752.policy q s.j)
    (hs : bs.all (scheduled q) = true)
    (hr : s.root ∈ available q D s.j s.far y bs) :
    certified D s y (lookup D s y bs) = true := by
  induction bs with
  | nil => simp [available] at hr
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    rw [lookup]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨ej,ef⟩,ed⟩,er⟩,es⟩ := h
      have a := hs.1
      simp only [scheduled, Bool.and_eq_true, decide_eq_true_eq, ej, ef] at a
      have z := List.all_eq_true.mp a.2 s.root er
      simp only [Bool.and_eq_true,decide_eq_true_eq] at z
      rw [certified,common, Bool.and_eq_true, Bool.and_eq_true, Nat.max_eq_right ed]
      refine ⟨⟨decide_eq_true ⟨a.1.1.1,a.1.1.2.1,a.1.1.2.2,z.1⟩,es⟩,?_⟩
      unfold sufficient fees
      rw [hp]
      exact Bool.and_eq_true_iff.mpr ⟨a.1.2,z.2⟩
    next h =>
      apply ih hs.2
      rw [available,List.flatMap_cons,List.mem_append] at hr
      rcases hr with hb|ht
      · split at hb
        next e =>
          exfalso
          apply h
          simp only [Bool.and_eq_true,fees,hp,List.contains_iff_mem] at e ⊢
          exact ⟨⟨e.1,hb⟩,e.2⟩
        next => simp at hb
      · exact ht

def has (x : Input) (s : Slot) (y : Mode) :=
  hits (available x.q (degree x) s.j s.far y (batches x.q)) s.root = true

theorem obtain_pass (x : Input) (s : Slot) (y : Mode)
    (hp : s.policy = WarmPolicy2752.policy x.q s.j)
    (hs : (batches x.q).all (scheduled x.q) = true)
    (hr : has x s y) (pos : s.root ≠ 0) :
    certified (degree x) s y (books x.q x.big s y) = true := by
  simp only [has,hits,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hr
  exact lookup_sound _ _ _ _ _ hp hs (hr.resolve_left pos)

def TestLaw (x : Input) (test : Check) (s : Slot) (y : Mode) :=
  test s y (books x.q x.big s y) = true

theorem validity (x : Input) (test : Check) (ss : List Slot)
    (h : ∀ s ∈ ss, s.root ≠ 0 → TestLaw x test s s.mode ∧
      TestLaw x test s (WarmForward2752.ordinary s.mode)) :
    valid test (books x.q x.big) ss = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [valid, Bool.and_eq_true]
    refine ⟨?_, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩
    by_cases z : s.root = 0
    · simp [z]
    obtain ⟨a,b⟩ := h s (by simp) z
    unfold TestLaw at a b
    simp only [a,b,Bool.or_true,Bool.and_true]

theorem slot_law (x : Input) (test : Check) (s : Slot) (y : Mode)
    (hp : s.policy = WarmPolicy2752.policy x.q s.j)
    (hs : (batches x.q).all (scheduled x.q) = true)
    (hr : has x s y) (pos : s.root ≠ 0)
    (ht : test = leftTest (degree x) ∧ s.j < 8 ∨ test = rightTest (degree x) ∧ 8 ≤ s.j) :
    TestLaw x test s y := by
  have h := obtain_pass x s y hp hs hr pos
  rcases ht with ⟨rfl,lt⟩|⟨rfl,le⟩
  · simpa only [certified,TestLaw,leftTest,lt,decide_true,Bool.and_true] using h
  · simpa only [certified,TestLaw,rightTest,le,decide_true,Bool.and_true] using h

theorem front_ok (x : Input) (hp : x.policy = WarmPolicy2752.policy x.q)
    (hs : (batches x.q).all (scheduled x.q) = true) (hr : required x = true) :
    fronts x (books x.q x.big) = true := by
  simp only [required,Bool.and_eq_true] at hr
  apply List.all_eq_true.mpr
  intro m _
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro far _
  apply validity
  intro s hmem pos
  obtain ⟨⟨j,b⟩,hj,rfl⟩ := List.mem_map.mp hmem
  suffices a : TestLaw x (leftTest (degree x))
      (WarmFront2752.item (pad x 170) x.policy (frontRoot x m k) (j,b)) ⟨pad x 170,false⟩ from ⟨a,a⟩
  have hd : owner m < 4 := by unfold owner; (repeat' split) <;> omega
  simp only [WarmFront2752.keys,List.mem_cons,List.mem_map,List.mem_filter,Prod.mk.injEq] at hj
  have casesj : (j < 4) ∨ (j ∈ [5,6,7] ∧ b = false) := by
    rcases hj with ⟨rfl,rfl⟩|⟨u,⟨hu,_⟩,rfl,rfl⟩
    · exact Or.inl hd
    · exact Or.inr ⟨by simpa using hu,rfl⟩
  refine slot_law x _ _ _ (congrFun hp j) hs ?_ pos (.inl ⟨rfl,?_⟩)
  · rcases casesj with h|⟨h,rfl⟩
    · have z := List.all_eq_true.mp hr.1.1.1.1 j (List.mem_range.mpr h)
      have u := List.all_eq_true.mp z b (by cases b <;> simp)
      simpa only [has,WarmFront2752.item,frontRoot,if_pos h] using List.all_eq_true.mp u k hk
    · have z := List.all_eq_true.mp hr.1.1.1.2 j h
      simp at h
      have hj4 : ¬ j < 4 := by omega
      simp only [has,WarmFront2752.item,frontRoot,if_neg hj4]
      split
      · exact z
      · simp [hits]
  · change j < 8
    simp at casesj
    omega

theorem rear_valid (x : Input) (ss : List Slot)
    (sorted : ss.Pairwise (fun a b => a.j < b.j))
    (h : ∀ s ∈ ss, s.root ≠ 0 → TestLaw x (rightTest (degree x)) s s.mode ∧
      (∀ t ∈ ss, s.j < t.j → t.root ≠ 0 →
        TestLaw x (rightTest (degree x)) s (WarmForward2752.ordinary s.mode))) :
    valid (rightTest (degree x)) (books x.q x.big) ss = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.pairwise_cons] at sorted
    rw [valid, Bool.and_eq_true]
    have sub : ∀ t ∈ ss, t ∈ s::ss := fun _ ht => List.mem_cons_of_mem _ ht
    refine ⟨?_, ih sorted.2 (fun u hu pos => ?_)⟩
    · by_cases z : s.root = 0
      · simp [z]
      obtain ⟨a,b⟩ := h s (by simp) z
      unfold TestLaw at a b
      by_cases act : active ss = true
      · obtain ⟨t,ht,ne⟩ := List.any_eq_true.mp act
        have e := b t (sub t ht) (sorted.1 t ht) (by simpa using ne)
        simp only [a,e,Bool.or_true,Bool.and_true]
      · simp [a,act]
    · obtain ⟨a,b⟩ := h u (sub u hu) pos
      exact ⟨a, fun t ht => b t (sub t ht)⟩

theorem rear_ok (x : Input) (hp : x.policy = WarmPolicy2752.policy x.q)
    (hs : (batches x.q).all (scheduled x.q) = true) (hr : required x = true) :
    backs x (books x.q x.big) = true := by
  simp only [required,Bool.and_eq_true] at hr
  apply List.all_eq_true.mpr
  intro v _
  apply List.all_eq_true.mpr
  intro l hl
  apply rear_valid
  · simp [back,WarmRear2752.batch,WarmRear2752.item]
  intro s hmem pos
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmem
  have g : 8 ≤ j ∧ j ≤ 11 := by simp at hj; omega
  have bit : v.testBit (j-8) = true := by
    apply Decidable.byContradiction; intro h
    simp [WarmRear2752.item,backRoot,h] at pos
  constructor
  · refine slot_law x _ _ _ (congrFun hp j) hs ?_ pos (.inr ⟨rfl,g.1⟩)
    simp only [has,WarmRear2752.item,backRoot,if_pos bit]
    by_cases iso : isolated v = true
    · rw [if_pos iso]
      have spec : j ∈ [10,11] := by
        simp [isolated] at iso
        simp at hj
        rcases iso with rfl|rfl <;>
          rcases hj with rfl|rfl|rfl|rfl <;> first | contradiction | simp
      have h := List.all_eq_true.mp hr.2 j spec
      exact List.all_eq_true.mp h l (by simp only [indices, if_pos iso] at hl; exact hl)
    · rw [if_neg iso]
      exact List.all_eq_true.mp hr.1.1.2 j hj
  · intro t ht lt ne
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    change j < k at lt
    have bit' : v.testBit (k-8) = true := by
      apply Decidable.byContradiction; intro h
      simp [WarmRear2752.item,backRoot,h] at ne
    have h3 : j ∈ [8,9,10] := by simp at hk ⊢; omega
    have iso : isolated v ≠ true := by
      simp [isolated]
      constructor <;> intro e <;> subst v <;>
        simp at h3 hk <;>
        rcases h3 with rfl|rfl|rfl <;>
        rcases hk with rfl|rfl|rfl|rfl <;> first | contradiction | omega
    refine slot_law x _ _ _ (congrFun hp j) hs ?_ pos (.inr ⟨rfl,g.1⟩)
    simp only [has,WarmRear2752.item,backRoot,if_pos bit,if_neg iso]
    exact List.all_eq_true.mp hr.1.2 j h3

def allModes (x : Input) :=
  (if x.q ≤ 12 then [false] else [false,true]).all fun big => required {x with big}

theorem ready_of_batches (x : Input) (hp : x.policy = WarmPolicy2752.policy x.q)
    (hs : (batches x.q).all (scheduled x.q) = true) (hr : allModes x = true) :
    ready (books x.q) x = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have e := List.all_eq_true.mp hr b hb
  rw [Bool.and_eq_true]
  exact ⟨front_ok {x with big := b} hp hs e, rear_ok {x with big := b} hp hs e⟩

theorem checked_cell (x : Input) (hp : x.policy = WarmPolicy2752.policy x.q)
    (hs : (batches x.q).all (scheduled x.q) = true) (hr : allModes x = true)
    (c : Cell) (hq : 12 ≤ x.q) (hk : c.k ≤ x.q) (h : c.s+c.p ≤ x.q) :
    check (books x.q) x c = true :=
  check_at x _ c hq hk h (ready_of_batches x hp hs hr)

end WarmBatches2752
