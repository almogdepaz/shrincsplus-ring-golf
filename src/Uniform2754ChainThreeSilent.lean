import Uniform2754ChainThreeWitness
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Witness part 2: the physical justification of
`docs/reduction/ThreeGridChanges.md` §7 "Credit a selected silent inner exit". Definition check:
`docs/reduction/scripts/three_grid_silent.py`, `geometry()`.

Coordinates: `cz x` is a site in `ZMod 2049`, so `cz (step x b) = 2 cz x + b` (`czStep`). `σ β = 1-2β`
is the oriented unit for target turn `β`. Put `v = d+1` and `u = d+2`. `Δ` is helper minus target at
`v`.

* `relGeom` is the script's `geometry()`, decided by the kernel over all `Δ` and bits. Suppose the
  selected inner covers child `β` (`2Δ+a' = 2σ+β`), there is no visit at `d` (`Δ ≠ σ`), no visit
  or send at `v`, and the helper is not centered at `u`. Then the helper turn at `v` equals the
  target turn `γ`, `γ ≠ β`, and the difference at `u` is `σ β`.
* `centered`: a helper on the target site at any date visits or sends at that date. So a zero
  difference before the cut leaves a retained flag (§7, "zero before the cut").
* `silentSite` / `silentSite'`: the path form for any helper and target `Contacts.Path`, with
  apartness at `u` or with no flag at `u`. `silentSame`: two helpers meeting the hypotheses for
  the same target have **the same site at u**.
* `seedSilent` / `seedSame`: the same statement for every seed of a support whose record
  (`recordView`) has the selected inner flag at `d` (as `innerOK` requires) and no flags at
  `d, d+1` (and `d+2`, or apartness at the cut). This holds on every subset of the filtered
  support.
* `Holds.silentSite`: on a physical draw, the helper selected by `planOf` at `d`, with no flags at
  `d+1` and apartness at `d+2`, sits at target site plus `σ (Event.turn r d)` at `d+2`.

Not here: the Lean definitions `silentSites` / `credit7` of §7 (they need `departAt`, `massAt` and
`lastCredit` of §3, none on main). Also not here: the first-use interval argument through `b+4`,
and the numeric `witness(v, sharp)` price in `three_grid_pairs.py`.

All hypotheses are flag or plan facts of the record. `relGeom` is unconditional. The silent
example of `ThreeGridSilent.md` (j = 11, helper 6149) meets them.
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

local notation "edge" => _root_.Short2755.Primary.RootGame.Alias29.step

namespace Silent

/-- A bit in `ZMod 2049`. -/
def bz (b : Bool) : ZMod 2049 := if b then 1 else 0

/-- The oriented unit for target turn `β`. -/
def σ (b : Bool) : ZMod 2049 := 1 - 2 * bz b

/-- A site in `ZMod 2049`. -/
def cz (x : Site) : ZMod 2049 := (x.val : ZMod 2049)

theorem czStep (x : Site) (b : Bool) : cz (edge x b) = 2 * cz x + bz b := by
  unfold cz bz
  simp only [_root_.Short2755.Primary.RootGame.Alias29.step]
  rw [ZMod.natCast_mod]
  cases b <;> simp

theorem czInj {x y : Site} (h : cz x = cz y) : x = y := by
  unfold cz at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact Fin.ext (by rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at h; exact h)

theorem bzNot (b : Bool) : bz (!b) = 1 - bz b := by
  cases b <;> simp [bz]

/-- The script's `geometry()`: the relative case analysis at `v` and `u`. -/
theorem relGeom : ∀ (β γ a : Bool) (Δ : ZMod 2049),
    (2 * σ β + bz β = 2 * Δ ∨ 2 * σ β + bz β = 2 * Δ + 1) →
    Δ ≠ σ β →
    2 * Δ + bz a - bz γ ≠ σ γ →
    2 * Δ + (1 - bz a) - bz γ ≠ σ γ →
    2 * Δ + bz a - bz γ ≠ 0 →
    2 * Δ + bz a - bz γ = σ β ∧ a = γ ∧ γ ≠ β := by
  unfold σ bz
  decide +kernel

/-- The view of helper path `P` against target path `w` at date `t`. -/
abbrev pv (P w : Contacts.Path) (t : ℕ) : View := watch (P.site t) (P.dir t) (Sibling w t)

theorem centered (P w : Contacts.Path) (t : ℕ) (h : P.site t = w.site t) :
    (pv P w t).visit ∨ (pv P w t).send := by
  simp only [pv,watch,Sibling,h]
  cases P.dir t <;> cases w.dir t <;> simp

theorem silentSite (P w : Contacts.Path) (d : ℕ)
    (cin : (pv P w d).covers (w.dir d)) (nv : ¬(pv P w d).visit)
    (nv1 : ¬(pv P w (d+1)).visit) (ns1 : ¬(pv P w (d+1)).send)
    (apart : P.site (d+2) ≠ w.site (d+2)) :
    cz (P.site (d+2)) = cz (w.site (d+2)) + σ (w.dir d) ∧
      P.dir (d+1) = w.dir (d+1) ∧ w.dir (d+1) ≠ w.dir d := by
  have f1 : cz (P.site (d+1)) = 2 * cz (P.site d) + bz (P.dir d) := by rw [P.follows,czStep]
  have g1 : cz (w.site (d+1)) = 2 * cz (w.site d) + bz (w.dir d) := by rw [w.follows,czStep]
  have f2 : cz (P.site (d+2)) = 2 * cz (P.site (d+1)) + bz (P.dir (d+1)) := by
    rw [P.follows,czStep]
  have g2 : cz (w.site (d+2)) = 2 * cz (w.site (d+1)) + bz (w.dir (d+1)) := by
    rw [w.follows,czStep]
  have y0 : cz (Sibling w d) = 2 * cz (w.site d) + (1 - bz (w.dir d)) := by
    unfold Sibling; rw [czStep,bzNot]
  have y1 : cz (Sibling w (d+1)) = 2 * cz (w.site (d+1)) + (1 - bz (w.dir (d+1))) := by
    unfold Sibling; rw [czStep,bzNot]
  simp only [pv,watch] at cin nv nv1 ns1
  rw [←P.follows] at cin nv
  have i0 : 2 * σ (w.dir d) + bz (w.dir d) = 2 * (cz (P.site (d+1)) - cz (w.site (d+1))) ∨
      2 * σ (w.dir d) + bz (w.dir d) = 2 * (cz (P.site (d+1)) - cz (w.site (d+1))) + 1 := by
    rcases cin with c | c
    · left
      have e := congrArg cz c
      rw [czStep,czStep,y0] at e
      unfold σ bz at *
      simp only [Bool.false_eq_true,if_false] at e
      linear_combination e + 2 * g1
    · right
      have e := congrArg cz c
      rw [czStep,czStep,y0] at e
      unfold σ bz at *
      simp only [if_true] at e
      linear_combination e + 2 * g1
  have n0 : (cz (P.site (d+1)) - cz (w.site (d+1))) ≠ σ (w.dir d) := by
    intro e; apply nv; apply czInj
    rw [y0]; unfold σ at e
    linear_combination e + g1
  have n1 : 2 * (cz (P.site (d+1)) - cz (w.site (d+1))) + bz (P.dir (d+1)) - bz (w.dir (d+1)) ≠ σ (w.dir (d+1)) := by
    intro e; apply nv1; apply czInj
    rw [czStep,y1]; unfold σ at e
    linear_combination e
  have n2 : 2 * (cz (P.site (d+1)) - cz (w.site (d+1))) + (1 - bz (P.dir (d+1))) - bz (w.dir (d+1)) ≠ σ (w.dir (d+1)) := by
    intro e; apply ns1; apply czInj
    rw [czStep,y1,bzNot]; unfold σ at e
    linear_combination e
  have n3 : 2 * (cz (P.site (d+1)) - cz (w.site (d+1))) + bz (P.dir (d+1)) - bz (w.dir (d+1)) ≠ 0 := by
    intro e; apply apart; apply czInj
    linear_combination e + f2 - g2
  obtain ⟨q,r1,r2⟩ := relGeom _ _ _ (cz (P.site (d+1)) - cz (w.site (d+1))) i0 n0 n1 n2 n3
  exact ⟨by linear_combination q + f2 - g2,r1,r2⟩

theorem silentSite' (P w : Contacts.Path) (d : ℕ)
    (cin : (pv P w d).covers (w.dir d)) (nv : ¬(pv P w d).visit)
    (nv1 : ¬(pv P w (d+1)).visit) (ns1 : ¬(pv P w (d+1)).send)
    (nv2 : ¬(pv P w (d+2)).visit) (ns2 : ¬(pv P w (d+2)).send) :
    cz (P.site (d+2)) = cz (w.site (d+2)) + σ (w.dir d) :=
  (silentSite P w d cin nv nv1 ns1 fun e => (centered P w _ e).elim nv2 ns2).1

/-- Two helpers selected silently against the same target share the site at `u = d+2`. -/
theorem silentSame (P Q w : Contacts.Path) (d : ℕ)
    (hP : cz (P.site (d+2)) = cz (w.site (d+2)) + σ (w.dir d))
    (hQ : cz (Q.site (d+2)) = cz (w.site (d+2)) + σ (w.dir d)) :
    P.site (d+2) = Q.site (d+2) :=
  czInj (hP.trans hQ.symm)

#print axioms czStep
#print axioms czInj
#print axioms relGeom
#print axioms centered
#print axioms silentSite
#print axioms silentSite'
#print axioms silentSame

/-! ### Seeds of a support and the physical draw -/

/-- The helper path of a seed, as `look` reads it. -/
def seedPath (k : Fin 3) (u : Fin 64) (x : Seed) : Contacts.Path :=
  Coins.through x.2 (originOf k u x)

def targetPath (k : Fin 3) (u : Fin 64) (T : Directions) : Contacts.Path :=
  Coins.through T (root k u)

theorem lookEq (k : Fin 3) (u : Fin 64) (T : Directions) (x : Seed) (d : ℕ) :
    look k u T x d = pv (seedPath k u x) (targetPath k u T) d := rfl

variable {a : ℕ}

/-- Every seed whose record has the selected inner flag at `d` and no flags at `d, d+1, d+2`
sits at `σ` from the target at `d+2`. -/
theorem seedSilent (k : Fin 3) (u : Fin 64) (T : Directions) (x : Seed) (d : ℕ) (hd : d+2 < a)
    (Y : Trace a) (hY : Y = recordView k u T x a)
    (cin : (Y ⟨d,by omega⟩).covers (bitAt T d)) (nv : ¬(Y ⟨d,by omega⟩).visit)
    (nv1 : ¬(Y ⟨d+1,by omega⟩).visit) (ns1 : ¬(Y ⟨d+1,by omega⟩).send)
    (nv2 : ¬(Y ⟨d+2,hd⟩).visit) (ns2 : ¬(Y ⟨d+2,hd⟩).send) :
    cz ((seedPath k u x).site (d+2)) =
      cz ((targetPath k u T).site (d+2)) + σ (bitAt T d) := by
  subst hY
  exact silentSite' (seedPath k u x) (targetPath k u T) d cin nv nv1 ns1 nv2 ns2

/-- The same at the cut, with apartness in place of the flags at `d+2`. -/
theorem seedSilentCut (k : Fin 3) (u : Fin 64) (T : Directions) (x : Seed) (d : ℕ) (hd : d+1 < a)
    (Y : Trace a) (hY : Y = recordView k u T x a)
    (cin : (Y ⟨d,by omega⟩).covers (bitAt T d)) (nv : ¬(Y ⟨d,by omega⟩).visit)
    (nv1 : ¬(Y ⟨d+1,hd⟩).visit) (ns1 : ¬(Y ⟨d+1,hd⟩).send)
    (apart : (seedPath k u x).site (d+2) ≠ (targetPath k u T).site (d+2)) :
    cz ((seedPath k u x).site (d+2)) =
      cz ((targetPath k u T).site (d+2)) + σ (bitAt T d) := by
  subst hY
  exact (silentSite (seedPath k u x) (targetPath k u T) d cin nv nv1 ns1 apart).1

/-- All seeds meeting the tests share the site at `d+2`, on every subset of the support. -/
theorem seedSame (k : Fin 3) (u : Fin 64) (T : Directions) (x y : Seed) (d : ℕ)
    (hx : cz ((seedPath k u x).site (d+2)) = cz ((targetPath k u T).site (d+2)) + σ (bitAt T d))
    (hy : cz ((seedPath k u y).site (d+2)) = cz ((targetPath k u T).site (d+2)) + σ (bitAt T d)) :
    (seedPath k u x).site (d+2) = (seedPath k u y).site (d+2) :=
  silentSame _ _ _ d hx hy

#print axioms lookEq
#print axioms seedSilent
#print axioms seedSilentCut
#print axioms seedSame

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {B : Bucket (n+1)} {p : Atom n}

theorem observedEq (k : Fin 3) (r x : Ticket) (d : ℕ) :
    observed k r x d = pv (Event.path k x) (Event.path k r) d := rfl

/-- The physical form: the helper selected by the canonical plan at `d`, silent at `d+1` and
apart from the target at `d+2`, sits at `σ (Event.turn r d)` from the target at `d+2`. -/
theorem Holds.silentSite (h : Holds j s hj g k r B p) (d : Fin j.val) (a : Fin n)
    (sel : planOf j k r B d = some a)
    (nv1 : ¬(observed k r (B a.succ) (d.val+1)).visit)
    (ns1 : ¬(observed k r (B a.succ) (d.val+1)).send)
    (apart : (Event.path k (B a.succ)).site (d.val+2) ≠ (Event.path k r).site (d.val+2)) :
    cz ((Event.path k (B a.succ)).site (d.val+2)) =
      cz ((Event.path k r).site (d.val+2)) + σ (Event.turn r d.val) := by
  have sp := h.planSpec d
  rw [sel] at sp
  obtain ⟨nd,cin,_,_⟩ := sp
  rw [actualTurn r (by omega : d.val < 46)] at cin
  exact (Silent.silentSite _ _ d.val cin (noVisit nd a) nv1 ns1 apart).1

#print axioms observedEq
#print axioms Holds.silentSite

end Silent
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
