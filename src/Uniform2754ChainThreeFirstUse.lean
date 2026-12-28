import Uniform2754ChainRepairPhysicalFlow
import Uniform2754ChainRepairPhysicalDistant

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). The three-grid brief **FirstUse**
(`docs/reduction/ThreeGridLeanPlan.md`, "Physical comparisons common to both paths"), proving the
induction of `docs/reduction/Uniform2754WorkerThreeFirstUse.md` §1 ("Payment on a cold support") on
the physical seeds `D` realizing one cold label.

`FirstUse w D b E R` is the certificate of §1 for cut `b` and first admissible lane date `E`
(`E(A),E(B),E(C),E(D) = 12,16,20,24` at `b = 12`). It requires one payment `R`, the same for **all**
tests, such that `Sparse play blank V t R` holds on every subset `V ⊆ D` with a common site `y` at a
tested `t`:
* `aliases`: `E ≤ t < 36` and every seed of `V` is at an alias site of the target at `t`;
* `markers`: a marker site `t = i+1+a` with date `i ≥ max b (E-4)`, generation `a ≤ 8`, `t ≥ E`,
  `t < 36` and offset `0 ≤ x ≤ ⌊2^a/2⌋` in the frame of the target at `i` (the `inGroup.hit` form);
* `lateSites`: every site at `36 ≤ t ≤ 44`.
An empty subset costs zero (`Sparse` on `∅` is `0 ≤ R`).

Results, the cases of §1:
* Idle words carry the certificate unchanged; it restricts to subsets (`restrict`) and to a later
  lower date (`mono`), as needed because the earliest date cannot decrease through idles.
* First direct run (§1 item 1): a toll-one run in word `s` with `E ≤ s+r.first` has its common alias at
  `s+r.first`. `exitMass` gives the sparse exit mass `directMass r R` at `s+r.finalBit`, which is
  the input of the release lemmas (`Coins.leftBlock`, and the radius-keeping release of
  ReleaseSites). `direct` / `directValid` / `directReady` give the ordinary account
  `Credit.done s r R` on every subset of `D` (`Account.ready`).
* First mark (§1 item 2): a mark `u` with `max b (E-4) ≤ u.date` and `E ≤ u.date+1+u.grade` gives
  `Stored play w D u.date u.grade R` by `store`, using the certificate on the common site of each
  subset in `Club.one` (`club`; no sum over offsets). `markValid` / `markReady` give the marked
  account `.marked u R` on every subset.
* Never used (§1 item 3): with the pending start at 36 and a cardinality bound `N`, `input` gives the
  terminal `Flex.Input` with active parameter `R` and inactive bound `N` (`Distant.input`).

Hypotheses are jointly satisfiable: `FirstUse w D b E R` holds with `R = D.card * 2^44` for any `D`,
`b` and `E` (each test asks `T.card * 2^(44-t) ≤ R` for `T ⊆ D`; `firstUse_card`), and with `R = 0`
for `D = ∅`.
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
variable {w : Contacts.Path}

namespace Coins
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {D V : Finset Seed} {r : Run} {u : Visit} {b E E' s : ℕ} {R N : ℚ}

/-- The first-use certificate of First use §1 for one cold label (cut `b`, lane date `E`). -/
structure FirstUse (w : Contacts.Path) (D : Finset Seed) (b E : ℕ) (R : ℚ) : Prop where
  low : 0 ≤ R
  aliases : ∀ {V : Finset Seed} {t : ℕ} {y : Site}, E ≤ t → t < 36 → V ⊆ D →
    (∀ x∈V,(play x).site t=y) → (∀ x∈V,AliasSite ((play x).site t) (w.site t)) →
    Sparse play blank V t R
  markers : ∀ {V : Finset Seed} {i j : ℕ} {y : Site}, max b (E-4) ≤ i → j ≤ 8 → E ≤ i+1+j →
    i+1+j < 36 → V ⊆ D → (∀ x∈V,(play x).site (i+1+j)=y) →
    (∀ x∈V,∃ z,0 ≤ z ∧ z ≤ size j/2 ∧
      (frame w i).atSite j ((play x).site (i+1+j)) (1024+z)) →
    Sparse play blank V (i+1+j) R
  lateSites : ∀ {V : Finset Seed} {t : ℕ} {y : Site}, 36 ≤ t → t ≤ 44 → V ⊆ D →
    (∀ x∈V,(play x).site t=y) → Sparse play blank V t R

/-- The full-tape count `D.card * 2^44` passes every test. -/
theorem firstUse_card : FirstUse w D b E ((D.card:ℚ)*2^44) := by
  have k {V : Finset Seed} {t : ℕ} (sub : V ⊆ D) (ht : t ≤ 44) :
      Sparse play blank V t ((D.card:ℚ)*2^44) := by
    intro T st _
    have c : (T.card:ℚ) ≤ D.card := by exact_mod_cast card_le_card (st.trans sub)
    have p : (2:ℚ)^(44-t) ≤ 2^44 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul c p (by positivity) (by positivity)
  exact ⟨by positivity,fun _ hi sub _ _ => k sub (by omega),
    fun _ _ _ hi sub _ _ => k sub (by omega),fun _ hi sub _ => k sub hi⟩

namespace FirstUse
variable (h : FirstUse w D b E R)
include h

theorem restrict (sub : V ⊆ D) : FirstUse w V b E R :=
  ⟨h.low,fun lo hi q eq al => h.aliases lo hi (q.trans sub) eq al,
    fun lo sm age hi q eq hit => h.markers lo sm age hi (q.trans sub) eq hit,
    fun lo hi q eq => h.lateSites lo hi (q.trans sub) eq⟩

theorem mono (le : E ≤ E') : FirstUse w D b E' R :=
  ⟨h.low,fun lo hi q eq al => h.aliases (le.trans lo) hi q eq al,
    fun lo sm age hi q eq hit => h.markers ((max_le_max le_rfl (by omega)).trans lo) sm
      (le.trans age) hi q eq hit,
    fun lo hi q eq => h.lateSites lo hi q eq⟩

/-- First direct run (First use §1 item 1): the common alias pays `R`, hence the exit mass. -/
theorem exitMass (m : ∀ x∈D,Models (play x) w s r) (toll : r.toll=1) (v : r.valid)
    (stop : s+4≤36) (age : E ≤ s+r.first) :
    Sparse play blank D (s+r.finalBit) (directMass r R) := by
  have nz : r≠.dark := by rintro rfl; contradiction
  obtain ⟨_,_,_⟩ := Run.span v nz
  apply paidAt m nz v (by omega)
  exact h.aliases age (by omega) (Subset.refl _) (fun x hx => (Reentry.contact (m x hx) toll).2)
    (fun x hx => usedAlias _ _ (Reentry.contact (m x hx) toll).1)

theorem direct (m : ∀ x∈D,Models (play x) w s r) (toll : r.toll=1) (v : r.valid)
    (stop : s+4≤36) (age : E ≤ s+r.first) :
    Credit.holds w (s+4) D (Credit.done s r R) :=
  Credit.afterRun v (by rintro rfl; contradiction) stop m (h.exitMass m toll v stop age)

theorem directValid (m : ∀ x∈D,Models (play x) w s r) (toll : r.toll=1) (v : r.valid)
    (stop : s+4≤36) (age : E ≤ s+r.first) :
    Account.valid w (s+4) D (.ordinary (Credit.done s r R)) :=
  Account.afterDirect s r R (h.direct m toll v stop age)

/-- The ordinary account after the first direct run is ready on every subset. -/
theorem directReady (m : ∀ x∈D,Models (play x) w s r) (toll : r.toll=1) (v : r.valid)
    (stop : s+4≤36) (age : E ≤ s+r.first) :
    Account.ready w (s+4) D (.ordinary (Credit.done s r R)) :=
  fun _ sub => (h.restrict sub).directValid (fun x hx => m x (sub hx)) toll v stop age

/-- A marker group on any subset is a `Club` at price `R`, using only the common site. -/
theorem club {i j n : ℕ} (lo : max b (E-4) ≤ i) (l : i<36) (small : j≤8) (age : E ≤ i+1+j)
    (sub : V⊆D) (e : ∀ x∈V,inGroup (play x) w i 8 j n) :
    Club play w V i j R := by
  refine ⟨l,small,h.low,fun x m => (e x m).hit,?_⟩
  intro U q eq
  rcases U.eq_empty_or_nonempty with z|⟨x,m⟩
  · intro T st _
    have k : T=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (z ▸ st j)
    rw [k,card_empty,Nat.cast_zero,zero_mul]; exact h.low
  by_cases t36 : i+1+j < 36
  · exact h.markers lo small age t36 (q.trans sub) (fun y hy => eq y hy x m)
      (fun y hy => (e y (q hy)).hit)
  exact h.lateSites (by omega) (by omega) (q.trans sub) (fun y hy => eq y hy x m)

/-- First mark (First use §1 item 2): `store` with `M = R`. -/
theorem stored (real : ∀ x∈D,u.holds (play x) w) (lo : max b (E-4) ≤ u.date)
    (age : E ≤ u.date+1+u.grade) :
    Stored play w D u.date u.grade R :=
  store (s:=u.block) (d:=u.slot) u.small real (fun gr r8 sub e =>
    h.club lo u.early r8 (by unfold Visit.date at age; omega) sub e)

theorem markValid (ord : u.block=s) (real : ∀ x∈D,u.holds (play x) w)
    (lo : max b (E-4) ≤ u.date) (age : E ≤ u.date+1+u.grade) :
    Account.valid w (s+4) D (.marked u R) :=
  ⟨by unfold Visit.date; have := u.slot.isLt; omega,h.stored real lo age⟩

/-- The marked account after the first mark is ready on every subset. -/
theorem markReady (ord : u.block=s) (real : ∀ x∈D,u.holds (play x) w)
    (lo : max b (E-4) ≤ u.date) (age : E ≤ u.date+1+u.grade) :
    Account.ready w (s+4) D (.marked u R) :=
  fun _ sub => (h.restrict sub).markValid ord (fun x hx => real x (sub hx)) lo age

/-- Never used (First use §1 item 3): the terminal input with active parameter `R`. -/
theorem input (base : (D.card:ℚ) ≤ N) (start : ∀ x∈D,(play x).site 36≠w.site 36) :
    Flex.Input play w D .pending (fun b => if b then R else N) :=
  Distant.input (fun lo hi sub dest => h.lateSites lo hi sub dest) base start

end FirstUse
end Coins

#print axioms Coins.firstUse_card
#print axioms Coins.FirstUse.restrict
#print axioms Coins.FirstUse.mono
#print axioms Coins.FirstUse.exitMass
#print axioms Coins.FirstUse.direct
#print axioms Coins.FirstUse.directValid
#print axioms Coins.FirstUse.directReady
#print axioms Coins.FirstUse.club
#print axioms Coins.FirstUse.stored
#print axioms Coins.FirstUse.markValid
#print axioms Coins.FirstUse.markReady
#print axioms Coins.FirstUse.input
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
