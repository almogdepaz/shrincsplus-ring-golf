import Uniform2754ChainRepairReleased

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). The three-grid brief **ReleaseSites**
(`docs/reduction/ThreeGridLeanPlan.md`, "Physical comparisons common to both paths"), proving
`docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §1 ("The next payment after a release": the gap
paragraph, the price table and "Terminal requests").

It refines the radius-two departure `Coins.Depart` (`Uniform2754ChainRepairDepart`,
`Uniform2754ChainRepairLater`, `Uniform2754ChainRepairReleased`) by keeping the **actual** release
radius `rad ≤ 2` of the exit (`Choice.radius`: one unless `Run.wide`, which needs a singleton send).

* `Release w D d rad M`: the seeds `D` share one site at the exit date `d ≤ 36`, are released from
  the target with radius `rad ≤ 2`, and carry sparse mass `M` there. `leftRelease` builds it from an
  off-center direct exit (the plain choice; `leftBlock` with the radius kept), with `rad = 1` unless
  the run is wide (`radius_plain`).
* Minimum gaps (UnitReturn §1 "Gap"): a direct appointment (`Demand`) at `t ≥ d` has
  `t - d ≥ releaseGap rad`, which is 10 for a unit release and 9 for a double one (`demandGap`, from
  `ageNarrow`). The same holds for a marker of date `i ≥ d` (`markGap`, from `limits`). This is the
  marker-date premise of the brief; no bound is claimed at arbitrary later sites.
* Prices relative to the exit mass `M` (UnitReturn §1 table): an appointment in lane B or C costs
  `releasePrice rad d M = M / 2^(min (releaseGap rad) (44-d))`. This is `M/1024` for a unit release and
  `M/512` for a double one when `d ≤ 34` (`price_le`). It holds for a common direct site (`direct`)
  and for a marked appointment (`nextMark`). A lane-D appointment at least 11 turns later costs
  `M/2048` (`far`, `lateMark`); UnitReturn §1 uses it at `s+16 ≥ u+12`.
* Terminal requests (UnitReturn §1 "Terminal requests"): `input` gives `Flex.Input` with
  `W true = releasePrice rad d M` and `W false = M`. It covers toll-one runs at `36+first8` (`run`),
  dark runs by cardinality, every guard at 44, and every stamp, clamped at 44 (`stamped`). The pending
  start condition at 36 is the hypothesis `start`, taken from the physical start condition as in
  `Depart.input`.

The pin price `siteRate h = ceiling (2^h) / 2^h` is bounded by the two finite tables `rateTable`
(`siteRate h ≤ 2^-(min 10 h)`) and `farTable` (`siteRate h ≤ 1/2048` for `h ≥ 11`) by
`decide +kernel` on `h ≤ 44`.

Hypotheses are jointly satisfiable: `Release w ∅ d rad M` holds for every `d ≤ 36`, `rad ≤ 2` and
`M ≥ 0` (all fields are vacuous or `Sparse` on the empty set), and `leftRelease` produces nonempty
instances from any off-center direct exit with a sparse mass.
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
open PhysicalRanks Paired
variable {D S : Finset Seed} {r : Run} {M : ℚ} {s t d rad : ℕ}

/-- Minimum gap after a release of radius `rad` (UnitReturn §1): 10 for a unit release, 9 otherwise. -/
def releaseGap (rad : ℕ) : ℕ := if rad ≤ 1 then 10 else 9
/-- The gap, capped by the remaining turns to 44 (the analogue of `directLag`). -/
def releaseLag (rad d : ℕ) : ℕ := min (releaseGap rad) (44-d)
/-- Price of a B or C appointment relative to the exit mass `M` (UnitReturn §1 table). -/
def releasePrice (rad d : ℕ) (M : ℚ) : ℚ := M / 2^(releaseLag rad d)

theorem rateTable : ∀ i : Fin 45, siteRate i.val ≤ 1/(2:ℚ)^(min 10 i.val) := by
  decide +kernel

theorem farTable : ∀ i : Fin 45, 11 ≤ i.val → siteRate i.val ≤ 1/2048 := by
  decide +kernel

theorem siteRelease {m n : ℕ} (h : m ≤ n) (u : n ≤ 44) (l : releaseLag rad m ≤ n-m) :
    siteRate (n-m) ≤ 1/(2:ℚ)^(releaseLag rad m) := by
  refine (rateTable ⟨n-m,by omega⟩).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  have g : releaseGap rad ≤ 10 := by unfold releaseGap; split <;> omega
  exact pow_le_pow_right₀ (by norm_num) (show releaseLag rad m ≤ min 10 (n-m) from
    le_min ((min_le_left _ _).trans g) l)

/-- The prices of UnitReturn §1: `M/1024` after a unit release, `M/512` after a double one. -/
theorem price_le (hd : d ≤ 34) :
    releasePrice rad d M = if rad ≤ 1 then M/1024 else M/512 := by
  by_cases h : rad ≤ 1
  · rw [if_pos h,releasePrice,releaseLag,releaseGap,if_pos h,min_eq_left (by omega)]; norm_num
  · rw [if_neg h,releasePrice,releaseLag,releaseGap,if_neg h,min_eq_left (by omega)]; norm_num

/-- A plain direct exit has radius one unless the run is wide (singleton send). -/
theorem radius_plain : (Choice.plain r).radius = if r.wide then 2 else 1 := rfl

structure Release (w : Contacts.Path) (D : Finset Seed) (d rad : ℕ) (M : ℚ) : Prop where
  age : d ≤ 36
  narrow : rad ≤ 2
  sparse : Sparse play blank D d M
  same : ∀ x∈D,∀ y∈D,(play x).site d=(play y).site d
  away : ∀ x∈D,Released (play x) w d rad

/-- The old radius-two departure is the special case that forgets the radius. -/
theorem Release.depart (u : Release w D d rad M) : Depart w D d M := by
  refine ⟨u.age,u.sparse,u.same,fun x h => ?_⟩
  obtain ⟨z,a,b,c,e⟩ := u.away x h
  have n : (rad:ℤ) ≤ 2 := by exact_mod_cast u.narrow
  exact ⟨z,a,b,by omega,by omega⟩

/-- An off-center direct exit (plain choice) releases with its actual radius. -/
theorem leftRelease (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤36) (l : (r.atSlot 3).live≠true)
    (u : Sparse play blank D (s+r.finalBit) M) :
    Release w D (s+r.finalBit) (Choice.plain r).radius M := by
  obtain ⟨_,_,_⟩ := Run.span v h
  have k (x) (e : x∈D) : Choice.Matches (play x) w s (.plain r) := ⟨m x e,trivial⟩
  refine ⟨by omega,?_,u,fun x j y e => Choice.releasedSame (k x j) (k y e) h l,
    fun x j => Choice.released (k x j) h l⟩
  rw [radius_plain]; split <;> decide

namespace Release
variable (u : Release w D d rad M)
include u

theorem cost : 0 ≤ releasePrice rad d M := div_nonneg (sparseNonneg _ u.sparse) (by positivity)

theorem farCost : 0 ≤ M/2048 := div_nonneg (sparseNonneg _ u.sparse) (by norm_num)

/-- Gap to a direct appointment (UnitReturn §1 "Gap"), from `ageNarrow`. -/
theorem demandGap {x : Seed} (hx : x∈D) (h : Reentry.Demand (play x) w t) (ht : d ≤ t) :
    d + releaseGap rad ≤ t := by
  have e : Reentry.Demand (play x) w (d+(t-d)) := by rw [Nat.add_sub_of_le ht]; exact h
  have g := ageNarrow (u.away x hx) u.narrow e
  unfold releaseGap; split
  · have := g.2 (by assumption); omega
  · have := g.1; omega

/-- Gap to a marked appointment of date at least the release (UnitReturn §1 "Gap"), from `limits`. -/
theorem markGap {x : Seed} (hx : x∈D) {i j : ℕ} {z : ℤ} (h : d ≤ i)
    (e : markAt (play x) w i j z) : d + releaseGap rad ≤ i+1+j := by
  have k := Reentry.Partial.limits (i:=i) (j:=j) (x:=z) (rev:= !w.dir i) h (u.away x hx) e
  unfold releaseGap; split
  · have := k.2.2 (by assumption); omega
  · have := k.2.1 u.narrow; omega

theorem atSite (sub : S⊆D) (l : t≤44)
    (late : ∀ x∈S,d+releaseLag rad d≤t)
    (eq : ∀ x∈S,∀ y∈S,(play x).site t=(play y).site t) :
    Sparse play blank S t (releasePrice rad d M) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,m⟩
  · intro U q _
    have k : U=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (e ▸ q j)
    rw [k,card_empty,Nat.cast_zero,zero_mul];exact u.cost
  have v := late x m
  have h := Reentry.Partial.pin u.sparse sub (by omega : d≤t) l
    (fun y j => u.same y (sub j) x (sub m)) (fun y j => eq y j x m)
  apply sparseMono _ h (Subset.refl _)
  rw [releasePrice,←mul_one_div]
  exact mul_le_mul_of_nonneg_left (siteRelease (by omega) l (by omega)) (sparseNonneg _ u.sparse)

/-- A common direct appointment in lane B or C pays `releasePrice`. -/
theorem direct (sub : S⊆D) (l : t≤44) (ht : d ≤ t)
    (dem : ∀ x∈S,Reentry.Demand (play x) w t)
    (eq : ∀ x∈S,∀ y∈S,(play x).site t=(play y).site t) :
    Sparse play blank S t (releasePrice rad d M) :=
  u.atSite sub l (fun x hx => by
    have := u.demandGap (sub hx) (dem x hx) ht
    unfold releaseLag; omega) eq

/-- A marked appointment of date at least the release pays `releasePrice` on every common site. -/
theorem nextMark {i j n : ℕ} (h : d ≤ i) (l : i<36) (small : j≤8)
    (sub : S⊆D) (e : ∀ x∈S,inGroup (play x) w i 8 j n) :
    Club play w S i j (releasePrice rad d M) := by
  refine ⟨l,small,u.cost,fun x m => (e x m).hit,?_⟩
  intro V q eq
  refine u.atSite (q.trans sub) (by omega) ?_ eq
  intro x m
  obtain ⟨z,a,b,c⟩ := (e x (q m)).hit
  have p := size_pos j
  have := u.markGap (sub (q m)) (i:=i) (j:=j) (z:=z) h ⟨a,by omega,c⟩
  unfold releaseLag; omega

/-- Lane D: a common site at least 11 turns after the release costs `M/2048`. -/
theorem far (sub : S⊆D) (l : t≤44) (age : d+11≤t)
    (eq : ∀ x∈S,∀ y∈S,(play x).site t=(play y).site t) :
    Sparse play blank S t (M/2048) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,m⟩
  · intro U q _
    have k : U=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (e ▸ q j)
    rw [k,card_empty,Nat.cast_zero,zero_mul];exact u.farCost
  have h := Reentry.Partial.pin u.sparse sub (by omega : d≤t) l
    (fun y j => u.same y (sub j) x (sub m)) (fun y j => eq y j x m)
  apply sparseMono _ h (Subset.refl _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (farTable ⟨t-d,by omega⟩ (by dsimp;omega))
    (sparseNonneg _ u.sparse)

theorem lateMark {i j n : ℕ} (age : d+11 ≤ i+1+j) (l : i<36) (small : j≤8)
    (sub : S⊆D) (e : ∀ x∈S,inGroup (play x) w i 8 j n) :
    Club play w S i j (M/2048) :=
  ⟨l,small,u.farCost,fun x m => (e x m).hit,
    fun V q eq => u.far (q.trans sub) (by omega) age eq⟩

/-- Terminal toll-one run: its common prescribed alias at `36+first8` pays `releasePrice`. -/
theorem run (v : r.valid8) (e : r.toll=1) :
    ((Reentry.Partial.pool play w D r).card:ℚ) ≤ bits8 r * releasePrice rad d M := by
  have z := u.age
  obtain ⟨_,l,b⟩ := Run.span8 v (show r≠.dark by rintro rfl;contradiction)
  let V := Reentry.Partial.pool play w D r
  have m (x : Seed) (h : x∈V) : Models8 (play x) w r := (mem_filter.mp h).2
  have y : Sparse play blank V (36+r.first8) (releasePrice rad d M) := by
    refine u.atSite (filter_subset _ _) (by omega) ?_ (fun x h y g =>
      (prescribedSite8 (m x h) e).trans (prescribedSite8 (m y g) e).symm)
    intro x h
    have a := Run.arriving8 v e
    rw [←(m x h).2 _ (by omega)] at a
    have demand : Reentry.Demand (play x) w (36+r.first8) := Or.inl ((arrivalEq _ _ _).mp a)
    have := u.demandGap (mem_filter.mp h).1 demand (by omega)
    unfold releaseLag;omega
  rw [bits8,div_mul_eq_mul_div,one_mul]
  exact longPrice v (by rintro rfl;contradiction) y (Subset.refl _) m

/-- Terminal stamps: a stamp before 44 is a marker of date at least 36; at or beyond 44 clamp to 44. -/
theorem stamped {e : Pin} (hs : Flex.stamp w e) (c : Aux) :
    ((D.filter fun x => extendedSite (play x) c e.1=e.2).card:ℚ) ≤ releasePrice rad d M := by
  have a := u.age
  apply sparseCount (p:=play) (d:=min e.1 44)
  refine u.atSite (filter_subset _ _) (by omega) ?_ ?_
  · intro x j
    obtain ⟨m,k⟩ := mem_filter.mp j
    by_cases high : 44≤e.1
    · unfold releaseLag;omega
    have h : e.1≤44 := by omega
    rw [extendedSite,if_pos h] at k
    rw [min_eq_left h]
    obtain ⟨i,r,b,y,g,l,rfl⟩ := hs
    change d+releaseLag rad d ≤ 36+i.val+1+r
    have t := size_pos r
    have e : markAt (play x) w (36+i.val) r y := by
      refine ⟨g,by omega,?_⟩
      change (Reentry.Partial.frame w (36+i.val)).atSite r
        ((play x).site (36+i.val+1+r)) (1024+y)
      change (play x).site (36+i.val+1+r)=_ at k
      rw [k]; exact atTarget ..
    have := u.markGap m (by omega : d ≤ 36+i.val) e
    unfold releaseLag;omega
  intro x hx y hy
  have q := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases l : e.1≤44
  · simpa only [extendedSite,if_pos l,min_eq_left l] using q
  simp only [extendedSite,if_neg l] at q
  rw [min_eq_right (by omega : 44≤e.1)]
  exact singleStep q

/-- The terminal input after a release (UnitReturn §1 "Terminal requests"). -/
theorem input (start : ∀ x∈D,(play x).site 36≠w.site 36) :
    Flex.Input play w D .pending (fun b => if b then releasePrice rad d M else M) := by
  have a := u.age
  refine ⟨Or.inl rfl,?_,fun x j => iff_of_false (start x j) (by decide),?_,?_,?_⟩
  · intro e;cases e
    · exact sparseNonneg play u.sparse
    exact u.cost
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using u.run v e
    cases r with
    | dark =>
      have low : ((Reentry.Partial.pool play w D .dark).card:ℚ) ≤ M :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (sparseCount u.sparse)
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using low
    | initial n => cases n <;> simp [Run.atSlot,Reentry.Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (u.atSite (t:=44) (filter_subset _ _) le_rfl
      (fun _ _ => by unfold releaseLag;omega)
      (fun _ m _ v => (mem_filter.mp m).2.trans (mem_filter.mp v).2.symm))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => u.stamped he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]

end Release
end Coins

#print axioms Coins.rateTable
#print axioms Coins.farTable
#print axioms Coins.siteRelease
#print axioms Coins.price_le
#print axioms Coins.radius_plain
#print axioms Coins.Release.depart
#print axioms Coins.leftRelease
#print axioms Coins.Release.cost
#print axioms Coins.Release.farCost
#print axioms Coins.Release.demandGap
#print axioms Coins.Release.markGap
#print axioms Coins.Release.atSite
#print axioms Coins.Release.direct
#print axioms Coins.Release.nextMark
#print axioms Coins.Release.far
#print axioms Coins.Release.lateMark
#print axioms Coins.Release.run
#print axioms Coins.Release.stamped
#print axioms Coins.Release.input
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
