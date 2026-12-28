import WarmFeed2752
import WarmSlot2752

namespace WarmFeedBudget2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmFeed2752 WarmTotal2752
open WarmBound2752 WarmMenuGrowth2752
open WarmMenuFields2752 (radix charge)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

def Bound (B k : Nat) (e : Rows) := ∀ n, RowBound B k n 0 (e n)

variable {B i k l : Nat} {x : Mode} {e : Rows} {h : Level} {ts fs : List Level}
  {u : Family}

theorem raise (he : Bound B i e) (hi : i ≤ k) : Bound B k e := by
  intro n N
  exact Nat.le_trans (he n N) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi))

theorem layer_bound (hx : x.pad ≤ 194) (he : Bound B k e) (hu : FamilyBound B l u)
    (hl : l ≤ k) (gap : l*B+k*cost h ≤ k*B) (hm : ((h::ts).map cost).sum ≤ B) :
    FamilyBound B k (layer x e h ts u) := by
  intro n
  induction n with
  | zero =>
    intro r
    rw [layer,branch]
    split
    · exact he _
    split
    · rw [choices_zero _ _ _ _ _ (fun _ _ => rfl)]
      exact empty _ _ _ _
    split
    · exact repeated hx hu hl gap _ _ _
    · exact he _
  | succ n ih =>
    intro r
    rw [layer,branch]
    split
    · exact he _
    split
    · exact choose hx ih hm _
    split
    · exact repeated hx hu hl gap _ _ _
    · exact he _

def run (B : Nat) (fs : List Level) (i : Nat) :=
  (fs.map cost).reverse.foldl (WarmMenuFields2752.advance B) (i,true)

theorem run_cons (B i : Nat) (h : Level) (ts : List Level) :
    run B (h::ts) i = WarmMenuFields2752.advance B (run B ts i) (cost h) := by
  simp [run, List.reverse_cons, List.foldl_append]

theorem feed_bound (hx : x.pad ≤ 194) (he : Bound B i e)
    (hm : (fs.map cost).sum ≤ B) (ok : (run B fs i).2 = true) :
    i ≤ (run B fs i).1 ∧ FamilyBound B (run B fs i).1 (feed x e fs) := by
  induction fs with
  | nil =>
    refine ⟨Nat.le_refl _,?_⟩
    intro n r
    simp only [feed]
    split
    · exact he _
    · exact empty _ _ _ _
  | cons h ts ih =>
    have ht : (ts.map cost).sum ≤ B := by
      simp only [List.map_cons, List.sum_cons] at hm
      omega
    rw [run_cons] at ok ⊢
    simp only [WarmMenuFields2752.advance, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hi,hu⟩ := ih ht ok.1
    have inc := Nat.le_trans hi ok.2.1
    exact ⟨inc,layer_bound hx (raise he inc) hu ok.2.1 ok.2.2 hm⟩

theorem run_slot (s i : Nat) (far : Bool) (policy : Nat → Nat) :
    run (radix s) (WarmSlot2752.menu s far policy) i = charge s far (i,true) := by
  unfold run WarmSlot2752.menu WarmMenuFields2752.charge WarmMenuFields2752.masses
  rw [List.map_map, ← List.map_reverse]
  rfl

theorem slot {s : Nat} {far : Bool} (hs : (s,far) ∈ WarmMenuFields2752.slots)
    (hx : x.pad ≤ 194) (he : Bound (radix s) i e)
    (ok : (charge s far (i,true)).2 = true) (policy : Nat → Nat) (r : Nat) :
    Bound (radix s) (charge s far (i,true)).1 (out x e (WarmSlot2752.menu s far policy) r) := by
  have valid := WarmMenuFields2752.valid_of_mem hs
  simp only [WarmMenuFields2752.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have hm := Nat.le_trans (Nat.le_of_eq (WarmSlot2752.sum_eq s far policy)) valid.2
  rw [← run_slot s i far policy] at ok ⊢
  exact fun n => (feed_bound hx he hm ok).2 n r

theorem small {b D : Nat} {g : WarmSheet2752.Layout} (he : Bound (2^b) k e)
    (hk : k < 16384) (width : g.bits = (32+b)*D+4) : WarmRep2752.Small g D e := by
  intro n hn s j
  rw [width]
  exact digit (n := n) (j := 0) hk hn (he n) s j

end WarmFeedBudget2752
