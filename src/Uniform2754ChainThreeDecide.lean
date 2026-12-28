import Uniform2754ChainThreeGrid
/-!
Decidable forms of the three-grid predicates `active`, `feasible` and
`eligible`, and a restatement of `fraction` whose `if` on `cubic` uses the
list-membership decision, so that the kernel can evaluate them.

The definitions on `main` sit under `open scoped Classical`; `cubic` and
`inRange` are plain definitions, so an `if` on them elaborates with the
classical instance. Here each predicate gets an instance built from its
unfolded content, and each mirror is proved equal to the original.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset
noncomputable section

instance activeDecidable (j : Fin 44) (k : Fin 3) : Decidable (active j k) :=
  decidable_of_iff ((1 ≤ j.val ∧ j.val ≤ 27) ∧ 5 ≤ k.val + j.val) Iff.rfl

namespace Grant
namespace Project

variable {n : ℕ}

instance feasibleDecidable (j : Fin 44) (s k : Fin 3) (p : Atom n) :
    Decidable (feasible j s k p) :=
  match p with
  | ⟨_, none⟩ => decidable_of_iff ((6 ≤ k.val+j.val ∨ s=2) ∧ True) Iff.rfl
  | ⟨e, some (_,⟨i,_⟩)⟩ =>
    decidable_of_iff ((6 ≤ k.val+j.val ∨ s=2) ∧ 6 ≤ k.val+(j.val+e.val)+i.val) Iff.rfl

/-- `needed` with the `cubic` test decided by list membership. -/
def needed' (n : ℕ) (j : Fin 44) (e : ℕ) : ℕ :=
  if j.val ∈ ([19,23,25,26,27] : List ℕ) then 0 else demand n (Ordinary2754.cap n) j e

theorem needed_eq (n : ℕ) (j : Fin 44) (e : ℕ) : needed n j e = needed' n j e := by
  unfold needed needed'
  by_cases h : cubic j
  · rw [if_pos h, if_pos (show j.val ∈ ([19,23,25,26,27] : List ℕ) from h)]
  · rw [if_neg h, if_neg (show ¬ j.val ∈ ([19,23,25,26,27] : List ℕ) from h)]

def fraction' (j : Fin 44) (e : ℕ) : Extra n e → ℚ
  | none => if needed' n j e = 0 then 1 else 0
  | some (_,⟨i,x⟩) => if needed' n j e = 0 then 0 else point (needed' n j e) e i.val x.val

theorem fraction_eq (j : Fin 44) (e : ℕ) (p : Extra n e) :
    fraction j e p = fraction' j e p := by
  rcases p with _ | ⟨l,i,x⟩
  · simp only [fraction, fraction', needed_eq]
  · simp only [fraction, fraction', needed_eq]

theorem fraction_fun (j : Fin 44) (e : ℕ) :
    (fraction j e : Extra n e → ℚ) = fraction' j e :=
  funext (fraction_eq j e)

/-- `cost` with `fraction'` in place of `fraction`. -/
def cost' (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (p : Atom n) :=
  (Event.width k : ℚ) * 2^(cut j s hj).val * 2 * fraction' j p.1.val p.2

theorem cost_eq (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (p : Atom n) :
    cost j s hj k p = cost' j s hj k p := by
  unfold cost cost'
  rw [fraction_eq]

theorem notRange (g : Fin 3 ↪ Fin n) (l : Fin n) :
    l ∉ Set.range g ↔ g 0 ≠ l ∧ g 1 ≠ l ∧ g 2 ≠ l := by
  constructor
  · intro h
    exact ⟨fun e => h ⟨0,e⟩, fun e => h ⟨1,e⟩, fun e => h ⟨2,e⟩⟩
  · rintro ⟨a,b,c⟩ ⟨y,hy⟩
    fin_cases y
    · exact a hy
    · exact b hy
    · exact c hy

/-- At the roles used by the grid, "not a role" means label index at least 3. -/
theorem notRangeRoles (i : Fin 25) (l : Fin (i.val+4)) :
    l ∉ Set.range (roles i) ↔ 3 ≤ l.val := by
  constructor
  · intro h
    by_contra lo
    exact h ⟨⟨l.val,by omega⟩, Fin.ext rfl⟩
  · rintro h ⟨y,hy⟩
    have e := congrArg Fin.val hy
    simp only [roles, Fin.castLEEmb_apply, Fin.val_castLE] at e
    omega

namespace Opening

/-- `eligible` with every conjunct in a kernel-decidable form. -/
def eligible' (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) : Prop :=
  feasible j s k p ∧ 0 < fraction' j p.1.val p.2 ∧ p.1.val ≤ remaining j ∧
    match p.2 with
    | none => True
    | some (l,_) => g 0 ≠ l ∧ g 1 ≠ l ∧ g 2 ≠ l

instance eligibleDecidable (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) : Decidable (eligible' j s g k p) :=
  match p with
  | ⟨e, none⟩ => decidable_of_iff
      (feasible j s k ⟨e,none⟩ ∧ 0 < fraction' j e.val none ∧ e.val ≤ remaining j ∧ True)
      Iff.rfl
  | ⟨e, some (l,t)⟩ => decidable_of_iff
      (feasible j s k ⟨e,some (l,t)⟩ ∧ 0 < fraction' j e.val (some (l,t)) ∧
        e.val ≤ remaining j ∧ (g 0 ≠ l ∧ g 1 ≠ l ∧ g 2 ≠ l))
      Iff.rfl

theorem eligible_iff (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) :
    eligible j s g k p ↔ eligible' j s g k p := by
  rcases p with ⟨e, _ | ⟨l,t⟩⟩
  · simp only [eligible, eligible', fraction_eq]
  · simp only [eligible, eligible', fraction_eq, notRange]

/-- `subtotal` with the decidable `eligible'`. -/
def subtotal' (U : Caps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s : Fin 3, ∑ p : Atom (i.val+4),
    cost j s h.1.2 k p * (if eligible' j s (roles i) k p then avg (U i j k s p) else 0))

theorem subtotal_eq (U : Caps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :
    subtotal U i j k h = subtotal' U i j k h := by
  unfold subtotal subtotal'
  congr 2
  refine sum_congr rfl fun s _ => sum_congr rfl fun p _ => ?_
  congr 1
  by_cases h : eligible j s (roles i) k p
  · rw [if_pos h, if_pos ((eligible_iff ..).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((eligible_iff ..).mpr h'))]

def overrun' (U : Caps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (subtotal' U i j k h - tripleCell i j k) else 0

theorem overrun_eq (U : Caps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :
    overrun U i j k = overrun' U i j k := by
  unfold overrun overrun'
  by_cases h : active j k
  · rw [dif_pos h, dif_pos h, subtotal_eq]
  · rw [dif_neg h, dif_neg h]

/-- Caps that do not depend on the head bits. -/
abbrev FlatCaps := ∀ i : Fin 25, ∀ _ : Fin 44, Fin 3 → Fin 3 → Atom (i.val+4) → ℚ

def lift (V : FlatCaps) : Caps := fun i j k s p _ => V i j k s p

/-- `subtotal'` at flat caps, with the average over head bits removed. -/
def flatSubtotal (V : FlatCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s : Fin 3, ∑ p : Atom (i.val+4),
    cost' j s h.1.2 k p * (if eligible' j s (roles i) k p then V i j k s p else 0))

theorem flatSubtotal_eq (V : FlatCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :
    subtotal' (lift V) i j k h = flatSubtotal V i j k h := by
  unfold subtotal' flatSubtotal lift
  simp only [avgConst, cost_eq]

def flatOverrun (V : FlatCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (flatSubtotal V i j k h - tripleCell i j k) else 0

theorem flatOverrun_eq (V : FlatCaps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :
    overrun (lift V) i j k = flatOverrun V i j k := by
  rw [overrun_eq]
  unfold overrun' flatOverrun
  by_cases h : active j k
  · rw [dif_pos h, dif_pos h, flatSubtotal_eq]
  · rw [dif_neg h, dif_neg h]

/-- A row of `bound` in `byGrid` at flat caps, in the form a kernel check targets. -/
theorem boundRow (V : FlatCaps) (i : Fin 25)
    (h : (∑ j, ∑ k, flatOverrun V i j k) ≤ (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    (∑ j, ∑ k, overrun (lift V) i j k) ≤ (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k := by
  simpa only [flatOverrun_eq] using h

#print axioms needed_eq
#print axioms fraction_eq
#print axioms cost_eq
#print axioms notRange
#print axioms notRangeRoles
#print axioms eligible_iff
#print axioms subtotal_eq
#print axioms overrun_eq
#print axioms flatSubtotal_eq
#print axioms flatOverrun_eq
#print axioms boundRow

end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
