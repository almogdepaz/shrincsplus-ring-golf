import Uniform2754ChainThreeProfilePrice

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). The three-grid brief **TargetAverage**
(`docs/reduction/ThreeGridLeanPlan.md`, "Physical comparisons common to both paths"), for
`docs/reduction/Uniform2754WorkerThreeFirstUse.md` §3 "Where to average" and
`docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §7 "Joint target average".

`costAt` (`Uniform2754ChainThreeTrim`) evaluates the trimmed row at the zero extension of the head.
`costEq` and `chargeEq` (`Uniform2754ChainThreeProfilePrice`) then express the opening charge as a
head average of that value. A revised price that inspects the target bits after the head cannot use
the zero extension. This module keeps the inner mean over the actual continuation.

* Averaging (`splitTape`, `avgProd`): `headInner` splits the uniform direction average into a head
  `p : Fin d → Bool` and an inner continuation `q`, with no prefix-invariance hypothesis.
  `headSplit` splits a head again at `m ≤ e` (`joinHead`, `joinHead_low`, `joinHead_high`). At
  cut 8 the head already holds `δ = 7-j` bits of the 12-bit continuation; `headSplit` lets the
  remaining `12-δ` bits (inner) be averaged before the `δ` bits at a fixed prefix.
* Trimmed cost as an inner mean: `costInner` is the mean of the trimmed row over every
  continuation of the head. `costAt_eq_inner` shows it equals `costAt`, because the row reads only
  the head. Hence `costEqInner` (the analogue of `costEq`) and `chargeInner_eq`: the charge with the
  inner mean is the same sum of trimmed idle prices as `chargeEq`.
* Empty supports pay zero: `absentInner` (from `Prune.absent`); `chargeInner` sums over
  `reachableRows` only, as `charge` does after `prune`.
* `chargeLe`: for fixed support and rank code (the profile `z`), any revised per-direction price
  `F z t` that bounds the trimmed row on every continuation of a reachable head bounds the charge
  by the head mean of `∑ z, (mean over q of F z (append r q)) * factor z`. The mean is taken of `F`
  itself on one shared continuation. When `F z` is a product over the three named roles, the mean
  of the product is kept; it is not replaced by a product of marginal means.

Hypotheses are jointly satisfiable: in `chargeLe`, `F z t := rowValue ...` itself (the trimmed row)
satisfies `le`. The hypothesis `fnn` holds whenever `factor` is nonnegative; it is a product of
counts and `Load.unitCap k`, and `fnn` is a hypothesis here because this module does not prove the
sign of `Load.unitCap`.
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

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept

namespace Opening

variable {d m e : ℕ}

/-- The uniform direction average as a head average of the inner average over continuations. -/
theorem headInner (hd : d ≤ 46) (f : Directions → ℚ) :
    avg f = avg (fun p : Fin d → Bool => avg (fun q : Fin (46-d) → Bool => f (append p q))) := by
  rw [avgCongr (splitTape hd),avgProd]
  rfl

/-- Join a short head `p` and the next `e-m` bits `y` into a head of length `e`. -/
def joinHead (p : Fin m → Bool) (y : Fin (e-m) → Bool) : Fin e → Bool :=
  fun i => if h : i.val < m then p ⟨i.val,h⟩ else y ⟨i.val-m,by omega⟩

theorem joinHead_low (p : Fin m → Bool) (y : Fin (e-m) → Bool) (i : Fin e) (h : i.val < m) :
    joinHead p y i = p ⟨i.val,h⟩ := by
  simp only [joinHead,dif_pos h]

theorem joinHead_high (p : Fin m → Bool) (y : Fin (e-m) → Bool) (i : Fin e) (h : ¬ i.val < m) :
    joinHead p y i = y ⟨i.val-m,by omega⟩ := by
  simp only [joinHead,dif_neg h]

def splitHead (hm : m ≤ e) : (Fin e → Bool) ≃ (Fin m → Bool) × (Fin (e-m) → Bool) where
  toFun r := (fun i => r ⟨i.val,by omega⟩,fun i => r ⟨i.val+m,by omega⟩)
  invFun z := joinHead z.1 z.2
  left_inv r := by
    funext i
    change joinHead (fun i : Fin m => r ⟨i.val,by omega⟩) (fun i : Fin (e-m) => r ⟨i.val+m,by omega⟩) i = r i
    by_cases h : i.val < m
    · rw [joinHead_low _ _ i h]
    · rw [joinHead_high _ _ i h]
      exact congrArg r (Fin.ext (by dsimp; omega))
  right_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact joinHead_low z.1 z.2 ⟨i.val,by omega⟩ i.isLt
    · change joinHead z.1 z.2 ⟨i.val+m,by omega⟩ = z.2 i
      rw [joinHead_high _ _ _ (by dsimp; omega)]
      exact congrArg z.2 (Fin.ext (by dsimp; omega))

/-- A head average split again at `m`: the later bits are averaged at a fixed shorter prefix. -/
theorem headSplit (hm : m ≤ e) (g : (Fin e → Bool) → ℚ) :
    avg g = avg (fun p : Fin m → Bool => avg (fun y : Fin (e-m) → Bool => g (joinHead p y))) := by
  rw [avgCongr (splitHead hm),avgProd]
  rfl

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {p : Atom n} {W : Price}

/-- The trimmed row of one profile, as in `costAt`. -/
def trimmedRow (z : Profile n j) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (W : Price) (t : Directions) :=
  rowValue (((z.pool s hj g k p).trim (alignedStart j)).tighten (alignedStart j)) (alignedStart j)
    (fun b => (CarrierSupply.binTable (n+1) (W b)).step b) t

/-- The trimmed cost as the inner mean over every continuation of the head. -/
def costInner (z : Profile n j) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (W : Price) (r : HeadBits j) :=
  avg (fun q : Fin (46-alignedStart j) → Bool => trimmedRow z s hj g k p W (append r q))

theorem headPrefix (hj : j.val ≤ 27) (r : HeadBits j) (q q' : Fin (46-alignedStart j) → Bool) :
    samePrefix (alignedStart j) (append r q) (append r q') := by
  have hd : alignedStart j ≤ 46 := (safeCut hj).trans (by decide)
  intro i hi
  exact (first hd r q ⟨i,hi⟩).trans (first hd r q' ⟨i,hi⟩).symm

theorem rowPrefix (z : Profile n j) (r : HeadBits j) (q q' : Fin (46-alignedStart j) → Bool) :
    trimmedRow z s hj g k p W (append r q) = trimmedRow z s hj g k p W (append r q') := by
  have h := headPrefix hj r q q'
  exact tightenedValue _ _ _ (trimEq h (h.profileEq z hj s g k p))

theorem costAt_eq_inner (z : Profile n j) (r : HeadBits j) :
    costAt z s hj g k p W r = costInner z s hj g k p W r := by
  unfold costInner
  have e : (fun q : Fin (46-alignedStart j) → Bool => trimmedRow z s hj g k p W (append r q)) =
      fun _ => costAt z s hj g k p W r := funext fun q => rowPrefix z r q (fun _ => false)
  rw [e,avgConst]

/-- `costEq` with the inner mean over the actual continuation in place of the zero extension. -/
theorem costEqInner (z : Profile n j) :
    (((z.pool s hj g k p).trim (alignedStart j)).tighten (alignedStart j)).idlePrice
      k (alignedStart j) W = Load.unitCap k * (avg (costInner z s hj g k p W) *
        Fintype.card Directions * (z.pool s hj g k p).codes.card / Fintype.card Ticket) /
        Fintype.card (Bucket (n+1)) := by
  rw [costEq,show costAt z s hj g k p W = costInner z s hj g k p W from
    funext fun r => costAt_eq_inner z r]

/-- Empty supports pay zero in the inner form. -/
theorem absentInner {z : Profile n j} {r : HeadBits j} (h : ¬present s hj g k p r z) :
    costInner z s hj g k p W r = 0 := by
  rw [←costAt_eq_inner]; exact absent W h

/-- The opening charge with the inner mean, as a head average over reachable rows. -/
def chargeInner (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) (W : Price) :=
  avg (fun r : HeadBits j => ∑ z ∈ reachableRows s hj g k p r,
    costInner z s hj g k p W r * factor j g k p z)

theorem chargeInner_eq : chargeInner s hj g k p W = charge s hj g k p W := by
  unfold chargeInner charge
  congr 1
  funext r
  exact sum_congr rfl fun z _ => by rw [costAt_eq_inner]

/-- The charge is still the sum of trimmed idle prices (`chargeEq`) in the inner form. -/
theorem chargeInnerEq :
    chargeInner s hj g k p W =
      ∑ z ∈ profiles s hj g k p,
        (((z.pool s hj g k p).trim (alignedStart j)).tighten (alignedStart j)).idlePrice
          k (alignedStart j) W := by
  rw [chargeInner_eq,chargeEq]

/-- A revised per-direction price inside the inner mean bounds the charge. -/
theorem chargeLe (F : Profile n j → Directions → ℚ)
    (le : ∀ r : HeadBits j, ∀ z ∈ reachableRows s hj g k p r,
      ∀ q : Fin (46-alignedStart j) → Bool,
        trimmedRow z s hj g k p W (append r q) ≤ F z (append r q))
    (fnn : ∀ z, 0 ≤ factor j g k p z) :
    charge s hj g k p W ≤ avg (fun r : HeadBits j => ∑ z ∈ reachableRows s hj g k p r,
      avg (fun q : Fin (46-alignedStart j) → Bool => F z (append r q)) * factor j g k p z) := by
  rw [←chargeInner_eq]
  unfold chargeInner
  apply avgMono
  intro r
  apply sum_le_sum
  intro z hz
  exact mul_le_mul_of_nonneg_right (avgMono fun q => le r z hz q) (fnn z)

/-- `chargeLe` with the head split at `m` (cut 8: the `δ` head bits outside the inner mean). -/
theorem chargeLeSplit (hm : m ≤ alignedStart j) (F : Profile n j → Directions → ℚ)
    (le : ∀ r : HeadBits j, ∀ z ∈ reachableRows s hj g k p r,
      ∀ q : Fin (46-alignedStart j) → Bool,
        trimmedRow z s hj g k p W (append r q) ≤ F z (append r q))
    (fnn : ∀ z, 0 ≤ factor j g k p z) :
    charge s hj g k p W ≤ avg (fun a : Fin m → Bool =>
      avg (fun y : Fin (alignedStart j - m) → Bool =>
        ∑ z ∈ reachableRows s hj g k p (joinHead a y),
          avg (fun q : Fin (46-alignedStart j) → Bool => F z (append (joinHead a y) q)) *
            factor j g k p z)) := by
  refine (chargeLe F le fnn).trans (le_of_eq ?_)
  exact headSplit hm _

end Opening
end Project
end Grant

#print axioms Grant.Project.Opening.headInner
#print axioms Grant.Project.Opening.joinHead_low
#print axioms Grant.Project.Opening.joinHead_high
#print axioms Grant.Project.Opening.headSplit
#print axioms Grant.Project.Opening.headPrefix
#print axioms Grant.Project.Opening.rowPrefix
#print axioms Grant.Project.Opening.costAt_eq_inner
#print axioms Grant.Project.Opening.costEqInner
#print axioms Grant.Project.Opening.absentInner
#print axioms Grant.Project.Opening.chargeInner_eq
#print axioms Grant.Project.Opening.chargeInnerEq
#print axioms Grant.Project.Opening.chargeLe
#print axioms Grant.Project.Opening.chargeLeSplit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
