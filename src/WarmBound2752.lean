import WarmTotal2752
import WarmMenuGrowth2752
import WarmSheet2752

namespace WarmBound2752
open WarmDemand2752 WarmRaw2752 WarmTotal2752 WarmMenuGrowth2752
open WarmAction2752 (weight price fact)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def P : Nat := 2^32

theorem ceil_le {a b z : Nat} (hb : 0 < b) (ha : a ≤ b*z) :
    (a+b-1)/b ≤ z := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  rw [Nat.succ_mul, Nat.mul_comm z]
  omega

theorem price_le (r v : Nat) : price r v ≤ P := by
  cases r with
  | zero => simp [price]
  | succ r =>
    unfold price
    rw [Nat.shiftLeft_eq]
    exact ceil_le (by omega) (Nat.mul_le_mul_right P (Nat.min_le_left _ _))

theorem fact_pos (j : Nat) : 0 < fact j := by
  induction j with
  | zero => exact Nat.zero_lt_succ _
  | succ j ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem weight_le (j : Nat) : weight j ≤ P^j := by
  unfold weight
  dsimp only
  apply ceil_le (fact_pos j)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul (P^j)).symm)
    (Nat.mul_le_mul_right _ (fact_pos j))

def RowBound (B k n j : Nat) (u : Row) : Prop :=
  ∀ N, Good P B k n j (total N u)

def FamilyBound (B k : Nat) (u : Family) : Prop :=
  ∀ n r, RowBound B k n 0 (u n r)

theorem empty (B k n j : Nat) : RowBound B k n j zero := by
  intro N
  simp [Good, total_zero]

theorem one (B k n : Nat) (hk : 1024 ≤ k) : RowBound B k n 0 (unit n) := by
  cases n with
  | zero =>
    intro N
    simpa only [Good, total_unit, Nat.pow_zero, Nat.mul_one] using hk
  | succ n =>
    rw [unit_zero _ (by omega)]
    exact empty _ _ _ _

theorem repeated {B k l : Nat} {x : Mode} {h : Level} {u : Family}
    (hx : x.pad ≤ 194) (hu : FamilyBound B l u)
    (hl : l ≤ k) (gap : l*B+k*cost h ≤ k*B) (r n j : Nat) :
    RowBound B k n j (series x h u r n j) := by
  induction n generalizing j with
  | zero =>
    rw [series]
    split
    · intro N
      rw [total_scale]
      exact base hl (weight_le j) (hu _ _ N)
    · exact empty _ _ _ _
  | succ n ih =>
    rw [series]
    split
    · intro N
      rw [total_add, total_scale]
      exact shrink (merge gap (weight_le j) (hu (n+1) (r-j*h.v) N) (ih (j+1) N))
        (Nat.add_le_add (Nat.le_refl _) (total_push x h n N _ hx))
    · exact empty _ _ _ _

def charges (x : Mode) (u : Nat → Row) (n r N : Nat) (fs : List Level) :=
  fs.map fun f => (cost f, price r f.v * total N (push x f n (u (r-f.v))))

theorem charges_eq (x : Mode) (u : Nat → Row) (n r N : Nat) (fs : List Level) :
    paid (charges x u n r N fs) = total N (choices x u n r fs) ∧
    mass (charges x u n r N fs) = (fs.map cost).sum := by
  induction fs with
  | nil => simp [charges, paid, mass, choices, total_zero]
  | cons f fs ih =>
    simp only [charges, paid, mass, choices, List.map_cons, List.sum_cons,
      total_add, total_scale] at ih ⊢
    exact ⟨congrArg (_ + ·) ih.1, congrArg (_ + ·) ih.2⟩

theorem choose {B k n : Nat} {x : Mode} {u : Nat → Row} {fs : List Level}
    (hx : x.pad ≤ 194) (hu : ∀ r, RowBound B k n 0 (u r))
    (hm : (fs.map cost).sum ≤ B) (r : Nat) :
    RowBound B k (n+1) 0 (choices x u n r fs) := by
  intro N
  obtain ⟨a,b⟩ := charges_eq x u n r N fs
  rw [← a]
  apply WarmMenuGrowth2752.single _ (Nat.le_trans (Nat.le_of_eq b) hm)
  intro z hz
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
  refine ⟨_, _, hu (r-f.v) N, price_le r f.v, ?_⟩
  dsimp only
  exact Nat.le_trans (Nat.mul_le_mul_left _ (total_push x f n N (u (r-f.v)) hx))
    (Nat.le_of_eq (by ac_rfl))

theorem head_bound {B k l : Nat} {x : Mode} {h : Level} {ts : List Level} {u : Family}
    (hx : x.pad ≤ 194) (hu : FamilyBound B l u) (hk : 1024 ≤ k)
    (hl : l ≤ k) (gap : l*B+k*cost h ≤ k*B) (hm : ((h::ts).map cost).sum ≤ B) :
    FamilyBound B k (level x h ts u) := by
  intro n
  induction n with
  | zero =>
    intro r
    rw [level, pick]
    split
    · exact one _ _ _ hk
    split
    · rw [choices_zero _ _ _ _ _ (fun _ _ => rfl)]
      exact empty _ _ _ _
    split
    · exact repeated hx hu hl gap _ _ _
    · exact one _ _ _ hk
  | succ n ih =>
    intro r
    rw [level, pick]
    split
    · exact one _ _ _ hk
    split
    · exact choose hx ih hm _
    split
    · exact repeated hx hu hl gap _ _ _
    · exact one _ _ _ hk

inductive Budgets (B : Nat) : List Level → Nat → Prop where
  | nil : Budgets B [] 1024
  | cons {h : Level} {ts : List Level} {k l : Nat} (tail : Budgets B ts l)
      (inc : l ≤ k) (gap : l*B+k*cost h ≤ k*B)
      (sum : ((h::ts).map cost).sum ≤ B) : Budgets B (h::ts) k

theorem raw_bound {B k : Nat} {x : Mode} {fs : List Level}
    (hx : x.pad ≤ 194) (hb : Budgets B fs k) :
    1024 ≤ k ∧ FamilyBound B k (raw x fs) := by
  induction hb with
  | nil =>
    refine ⟨Nat.le_refl _, ?_⟩
    intro n r
    simp only [raw]
    split
    · exact one _ _ _ (Nat.le_refl _)
    · exact empty _ _ _ _
  | cons tail inc gap sum ih =>
    have hk := Nat.le_trans ih.1 inc
    exact ⟨hk, head_bound hx ih.2 hk inc gap sum⟩

theorem digit {b k n j D : Nat} {u : Row} (hk : k < 16384) (hd : n+j ≤ D)
    (hu : RowBound (2^b) k n j u) (s i : Nat) :
    u s i < 2^((32+b)*D+4) :=
  fits hk hd (shrink (hu (s+i)) (entry _ _ s i (by omega) (by omega)))

theorem bounded {b k D : Nat} {x : Mode} {fs : List Level} {g : WarmSheet2752.Layout}
    (hx : x.pad ≤ 194) (hb : Budgets (2^b) fs k) (hk : k < 16384)
    (hg : g.bits = (32+b)*D+4) : WarmSheet2752.Bounded g x fs D := by
  intro r n _ hn s i
  rw [hg]
  exact digit (n := n) (j := 0) hk hn ((raw_bound hx hb).2 n r) s i

end WarmBound2752
