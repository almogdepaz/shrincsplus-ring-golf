import WarmCoverage2752
import WarmFee2752

namespace WarmBookCoverage2752
open WarmFee2752 WarmSource2752 WarmPool2752 WarmBanks2752 WarmChain2752
open WarmCoverage2752 (sufficient covered_eq)
set_option maxHeartbeats 1800000
set_option Elab.async false

def leftTest (D : Nat) : Check := fun s y p =>
  common s y p && decide (s.j < 8) && sufficient (max D p.degree) (fees s) p.plan s.root

def rightTest (D : Nat) : Check := fun s y p =>
  common s y p && decide (8 ≤ s.j) && sufficient (max D p.degree) (fees s) p.plan s.root

theorem front_eq (D : Nat) : checkFront D = leftTest D := by
  funext s y p
  simp only [checkFront,leftTest,covered_eq]

theorem rear_eq (D : Nat) : checkRear D = rightTest D := by
  funext s y p
  simp [checkRear,rightTest,covered_eq]

def indices (v : Nat) : List Nat := if isolated v then [0,1,2,3,4,5,10,11] else [0]

def backs (x : Input) (book : Book) :=
  (List.range 16).all fun v => (indices v).all fun n =>
    valid (rightTest (degree x)) book (back x v n)

def fronts (x : Input) (book : Book) :=
  (List.range 16).all fun m => (List.range (x.q+1)).all fun k =>
    [false,true].all fun far => valid (leftTest (degree x)) book
      (WarmFront2752.side (pad x 170) x.policy (frontRoot x m k) (owner m) far)

theorem range_limit (q v n : Nat) (hq : 12 ≤ q) :
    let l := limit q v n
    l ≤ 5 ∨ l = 10 ∨ l = 11 := by
  simp only [limit]
  (repeat' split) <;> omega

theorem selected (x : Input) (c : Cell) (hq : 12 ≤ x.q) {p : Key}
    (hp : p ∈ rearGroup x c.s (rkey x c)) : p.2 ∈ indices p.1 := by
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hm,he⟩ := List.mem_filter.mp hl
  have eq := congrArg Prod.fst (beq_iff_eq.mp he)
  have g := range_limit x.q (c.v%16) (c.j+c.b) hq
  simp only [rkey,rearKey] at eq
  simp only [indices]
  by_cases i : isolated v = true
  · simp only [if_pos i,List.mem_range] at hm
    simp only [if_pos i,List.mem_cons,List.not_mem_nil]
    simp only [if_pos i] at eq
    split at eq
    · split at eq
      · omega
      · split at eq
        · split at eq <;> simp only at eq <;> omega
        · simp only at eq; omega
    · simp only at eq; omega
  · simpa [i] using hm

theorem checked_at (x : Input) (book : Bool → Book) (c : Cell)
    (hq : 12 ≤ x.q) (hk : c.k ≤ x.q)
    (fronts_ok : fronts x (book x.big) = true) (backs_ok : backs x (book x.big) = true) :
    checked book x c = true := by
  rw [checked,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro m hm
    have z := List.all_eq_true.mp fronts_ok m (List.mem_filter.mp hm).1
    unfold checkLeft
    rw [front_eq]
    exact List.all_eq_true.mp z c.k (List.mem_range.mpr (by omega))
  · apply List.all_eq_true.mpr
    intro p hp
    have hr := selected x c hq hp
    have hv : p.1 ∈ List.range 16 := by
      obtain ⟨v,hm,h⟩ := List.mem_flatMap.mp hp
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
      exact hm
    unfold checkRight
    rw [rear_eq]
    exact List.all_eq_true.mp (List.all_eq_true.mp backs_ok p.1 hv) p.2 hr

def ready (book : Bool → Book) (x : Input) :=
  (if x.q ≤ 12 then [false] else [false,true]).all fun big =>
    fronts {x with big} (book big) && backs {x with big} (book big)

theorem check_at (x : Input) (book : Bool → Book) (c : Cell)
    (hq : 12 ≤ x.q) (hk : c.k ≤ x.q) (hp : c.s+c.p ≤ x.q) (ok : ready book x = true) :
    check book x c = true := by
  have good : ∀ b ∈ (if x.q ≤ 12 then [false] else [false,true]),
      checked book {x with big := b} c = true := by
    intro b hb
    have e := List.all_eq_true.mp ok b hb
    simp only [Bool.and_eq_true] at e
    exact checked_at _ _ _ hq hk e.1 e.2
  rw [check, Bool.and_eq_true]
  constructor
  · exact good false (by split <;> simp)
  · by_cases h : x.q ≤ 12
    · have z : c.s+c.p ≤ 12 := by omega
      simp [z]
    · simp [good true (by simp [h])]

end WarmBookCoverage2752
