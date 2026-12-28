import WarmFeed2752

namespace WarmFusion2752
open WarmDemand2752 WarmRaw2752 WarmPacked2752 WarmChoice2752 WarmHorner2752
open WarmRep2752 (Inc)
open WarmFeed2752
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev Rel := Nat → Rows → Rows → Rows → Prop

structure Laws (R : Rel) (x y z : Mode) (D : Nat) (fs : List Level) : Prop where
  zero : ∀ d ≤ D, R d zeros zeros zeros
  add : ∀ {d a b c u v w}, R d a b c → R d u v w → R d (plus a u) (plus b v) (plus c w)
  scale : ∀ k, ∀ {d a b c}, R d a b c → R d (times k a) (times k b) (times k c)
  base : ∀ f ∈ fs, ∀ a b c, R 0 (Inc x f a) (Inc y f b) (Inc z f c)
  step : ∀ f ∈ fs, ∀ {d a b c}, d < D → R d a b c →
    R (d+1) (Inc x f a) (Inc y f b) (Inc z f c)

def Related (R : Rel) (d : Nat) (u v w : Family) :=
  ∀ r, R d (atR u r) (atR v r) (atR w r)

variable {R : Rel} {x y z : Mode} {D d : Nat} {fs ts : List Level} {h : Level}
  {u v w : Family} {a b c : Rows}

theorem combo (law : Laws R x y z D fs) (hd : d ≤ D)
    (prev : ∀ k < d, Related R k u v w) (r : Nat)
    (ls : List Level) (sub : ∀ f ∈ ls, f ∈ fs) :
    R d (combined x u r ls) (combined y v r ls) (combined z w r ls) := by
  induction ls with
  | nil =>
    rw [combine_nil,combine_nil,combine_nil]
    exact law.zero d hd
  | cons f ls ih =>
    rw [combine_cons,combine_cons,combine_cons]
    apply law.add _ (ih (fun g hg => sub g (List.mem_cons_of_mem _ hg)))
    apply law.scale
    have hf := sub f (by simp)
    cases d with
    | zero => exact law.base f hf _ _ _
    | succ d => exact law.step f hf hd (prev d (by omega) _)

theorem stages (law : Laws R x y z D fs) (hh : h ∈ fs) (hd : d ≤ D)
    (below : ∀ k ≤ D, Related R k u v w) (r j : Nat) :
    R d (stage x h u r j) (stage y h v r j) (stage z h w r j) := by
  induction d generalizing j with
  | zero =>
    rw [stage_step,stage_step y,stage_step z]
    split
    · exact law.add (law.base _ hh _ _ _) (law.scale _ (below _ hd _))
    · exact law.zero _ hd
  | succ d ih =>
    rw [stage_step,stage_step y,stage_step z]
    split
    · exact law.add (law.step _ hh hd (ih (by omega) _)) (law.scale _ (below _ hd _))
    · exact law.zero _ hd

theorem layers (law : Laws R x y z D (h::ts)) (start : ∀ k ≤ D, R k a b c)
    (below : ∀ k ≤ D, Related R k u v w) (hd : d ≤ D) :
    Related R d (layer x a h ts u) (layer y b h ts v) (layer z c h ts w) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r
    rw [layer_eq,layer_eq y,layer_eq z]
    split
    · exact start _ hd
    split
    · exact combo law hd (fun k hk => ih k hk (by omega)) r _ (fun _ a => a)
    split
    · exact stages law (by simp) hd below _ _
    · exact start _ hd

theorem fusion (law : Laws R x y z D fs) (start : ∀ k ≤ D, R k a b c) :
    ∀ d ≤ D, Related R d (feed x a fs) (feed y b fs) (feed z c fs) := by
  induction fs with
  | nil =>
    intro d hd r
    unfold atR
    by_cases hr : r = 0
    · simpa only [feed,hr,if_true] using start d hd
    · simp only [feed,if_neg hr]
      exact law.zero d hd
  | cons h ts ih =>
    have tail : Laws R x y z D ts :=
      ⟨law.zero,law.add,law.scale,
        fun f hf => law.base f (List.mem_cons_of_mem h hf),
        fun f hf => law.step f (List.mem_cons_of_mem h hf)⟩
    intro d hd
    exact layers law start (ih tail) hd

end WarmFusion2752
