import Uniform2752StrictCalls
import Uniform2752BridgeStrict
import Uniform2754CallsGate

/-!
The fresh owner visit of `Uniform2754CallsGate` at the 2,752 strict row: the request gate keeps
`Uniform2752.Bridge.strict.NS 0` ranks (`3199870010607987969621066592200204`, the only change from
`Alt131.NS 0`; `NX 0` and `CT 0` are the same), and the failure is charged at the sheet's rate
`strict2752.rate 0 = 1/2^19 + (3502/10^7)^14`.

* `SRequest`, `SRequest.mean`: the strict gate accepts `KH * NS 0 / Tt` (`gate_mean`).
* `failure_s`: `bill u + (1 - hit)^mF + refuse^14 ≤ rate 0`, from the strict checks
  (`Uniform2752.Bridge.checks_strict`: `loss 0 + tape + reject^14 ≤ rate 0`).
* `SRequest.rejection`, `SRequest.failure`: the failure probability of a fresh visit is at most
  `rate 0`.
* `OwnerPrice w`: the owner search price at `Sr 0` of the sheet and the owner fee `fee w`
  (`31132, 34612, 45472`), for any balanced tape whose acceptance is the strict one. This is a
  named hypothesis here; the 2,752 owner tables discharge it.
* `transfer_s`, `work_moment_s`, `SRequest.moment`: the work moment `E R^work ≤ Sr 0 * R^fee w`
  from `OwnerPrice w`.
* `SRequest.charge`: with at most `96` extra calls (`StrictCalls.reserve`), a fresh visit's stage
  is at most `z w.row * fresh u` (`Plan.Budget.fresh` of `Uniform2752DigestStep`).
-/
set_option autoImplicit false

namespace Uniform2752.StrictGate
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd bal_rsd share_merkle)
open Alias29.SearchCost Alt131
open Uniform2754 Uniform2754.Calls
open Uniform2752.StrictCalls (S fee reserve upper fresh_charge)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- The accepted ranks of the strict request gate. -/
def NSs : ℕ := Uniform2752.Bridge.strict.NS 0

theorem nx_eq : Uniform2752.Bridge.strict.NX 0 = NX 0 := rfl
theorem o_eq : Uniform2752.Bridge.strict.O 0 = mF := by decide +kernel

structure SRequest where
  t : ℕ
  s : Finset ℕ
  carry : t < CT 0
  range : ∀ n ∈ s, n < NX 0
  count : s.card = NSs

variable (r : SRequest) {w : Width}

def SRequest.good := gate 0 r.t r.s
def SRequest.anyOffer := offer 4 r.t

theorem SRequest.mean : (𝔼 v, bit r.good v) = ((KH * NSs : ℕ) : ℝ) / Tt := by
  have h := gate_mean (i:=4) (by decide) r.carry r.s r.range
  rw [r.count] at h
  exact h

/-! ### The failure bound at the strict rate -/

def hit : ℝ := ((KH * NSs : ℕ) : ℝ) / 2 ^ 144
def refuse : ℝ := ((NX 0 - NSs : ℕ) : ℝ) / NX 0

theorem rate_eq : S.rate 0 = Uniform2752.Bridge.rate Uniform2752.Bridge.strict 0 := rfl

theorem failure_s (u : ℕ) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    Shortage.bill u + (1 - hit)^mF + refuse^14 ≤ (S.rate 0 : ℝ) := by
  have hc := Uniform2752.Bridge.checks_strict 0 (by decide)
  have tb := Uniform2752.Bridge.tape_bound _ hc
  obtain ⟨_,_,_,h,_⟩ := hc
  have e := (Rat.cast_le (K:=ℝ)).mpr h
  have b := Offer.uniform u hu
  have hh : (Uniform2752.Bridge.chance Uniform2752.Bridge.strict 0 : ℝ) = hit := by
    unfold Uniform2752.Bridge.chance hit NSs; push_cast; rfl
  have hr : (Uniform2752.Bridge.reject Uniform2752.Bridge.strict 0 : ℝ) = refuse := by
    unfold Uniform2752.Bridge.reject refuse NSs; push_cast; rfl
  rw [hh, o_eq] at tb
  rw [rate_eq]
  push_cast at e
  rw [hr] at e
  have l0 : (39 / 2^36 : ℝ) ≤ (Uniform2752.Bridge.loss 0 : ℝ) := by
    norm_num [Uniform2752.Bridge.loss]
  linarith

def risk : ℝ := (1 - hit)^mF + refuse^14

theorem risk_nonneg : 0 ≤ risk := by
  have h : 0 ≤ 1 - hit := by norm_num [hit, NSs, Uniform2752.Bridge.strict, KH, A]
  exact add_nonneg (pow_nonneg h _) (Even.pow_nonneg (by decide : Even 14) _)

theorem SRequest.rejection (w : Width) :
    pr (fun p : Tape Node Ans w => Goodn merkleNodeOf rsd (shape w) p.1 ∧
      (outcome merkleNodeOf rsd r.good r.anyOffer p).2) ≤ risk := by
  refine pr_prod_le _ _ fun o => ?_
  by_cases g : Goodn merkleNodeOf rsd (shape w) o
  · simp only [g,true_and]
    have eg : (𝔼 v, bit r.good v) = hit := by
      rw [r.mean,hit,Tt,Nat.cast_pow,Nat.cast_ofNat]
    have ea : (𝔼 v, bit r.anyOffer v) = (allHit 4 : ℝ) :=
      offer_mean (i:=4) (by decide) r.carry
    have hy : (allHit 4 : ℝ) ≤ 1 := by exact_mod_cast (offer_check 4 (by decide)).1
    have hxy : hit ≤ (allHit 4 : ℝ) := by
      norm_num [hit,allHit,layer,Tt,KH,A,NSs,Uniform2752.Bridge.strict,NX]
    have hu : 0 ≤ refuse := by unfold refuse; positivity
    have hb : (allHit 4 : ℝ) - hit ≤ (allHit 4 : ℝ) * refuse := by
      norm_num [hit,refuse,allHit,layer,Tt,KH,A,NSs,Uniform2752.Bridge.strict,NX]
    have z := failT_le r.good r.anyOffer (offer_sub 4 r.t r.s) eg ea hy hxy hu hb _
      (Goodn.nodup merkleNodeOf rsd g) 14
    rw [Goodn.len merkleNodeOf rsd g,(profile_eq w).2.1] at z
    refine le_trans ?_ z
    unfold pr
    refine ex_le_ex fun f => ?_
    simp only [outcome,walk_lost,failT,le_refl]
  · simp only [g,false_and]
    simpa [pr] using risk_nonneg

theorem SRequest.failure (w : Width) :
    prob (fails (w:=w) merkleNodeOf rsd r.good r.anyOffer) ≤ (S.rate 0 : ℝ) := by
  let bad := flawed (w:=w) merkleNodeOf rsd
  let loss (p : Tape Node Ans w) := Goodn merkleNodeOf rsd (shape w) p.1 ∧
    (outcome merkleNodeOf rsd r.good r.anyOffer p).2
  have bd : pr (fun p : Fresh w => fails merkleNodeOf rsd r.good r.anyOffer p) ≤
      pr bad + pr (fun p : Fresh w => loss p.1) := by
    refine (pr_mono (Q := fun p => bad p ∨ loss p.1) ?_).trans (pr_or _ _)
    intro p h
    simp only [fails,Bool.or_eq_true,decide_eq_true_eq] at h
    unfold bad loss flawed
    unfold flawed at h
    tauto
  rw [pr_fst loss] at bd
  have hw : w.owners = 16 ∨ w.owners = 32 ∨ w.owners = 64 := by cases w <;> decide
  have eq : prob (fails (w:=w) merkleNodeOf rsd r.good r.anyOffer) =
      pr (fun p : Fresh w => fails merkleNodeOf rsd r.good r.anyOffer p) := by
    unfold prob pr
    apply Finset.expect_congr rfl
    intro p _
    split_ifs <;> simp_all
  rw [eq]
  refine (bd.trans (add_le_add (expanded_loss merkleNodeOf share_merkle rsd balanced w)
    (r.rejection w))).trans ?_
  rw [risk,←add_assoc]
  exact failure_s _ hw

/-! ### The work moment from the owner price -/

/-- The owner search price at the strict sheet: the input the 2,752 owner tables supply. -/
def OwnerPrice (w : Width) : Prop :=
  ∀ {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Nonempty V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool),
    (∀ b ≤ 9, Bal fun v => res b (π v)) →
    (𝔼 v, if acc v then (1 : ℝ) else 0) = ((KH * NSs : ℕ) : ℝ) / Tt →
    Weighted.offered π res Owner.ftsWeight acc R (shape w) (limits w).length +
      Shortage.bill w.owners * R ^ (722181 + cost (search w)) ≤ (S.Sr 0 : ℝ) * R ^ fee w

section transfer
variable {N V Ω : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype Ω] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = ((KH * NSs : ℕ) : ℝ) / Tt)

include bal hx in
theorem transfer_s (price : OwnerPrice w) (visit : Ω → Visit w) (tape : Ω → Tape N V w)
    (bad : Ω → Bool)
    (uniform : ∀ g : Tape N V w → ℝ, (𝔼 a, g (tape a)) = 𝔼 p, g p)
    (good : ∀ a, bad a = false →
      Goodn π res (shape w) (tape a).1 ∧ (visit a).work ≤ needed π res acc (tape a))
    (loss : (𝔼 a, if bad a then (1 : ℝ) else 0) ≤ Shortage.bill w.owners) :
    (𝔼 a, R ^ (visit a).work) ≤ (S.Sr 0 : ℝ) * R ^ fee w := by
  let g : Tape N V w → ℝ := fun p =>
    if Goodn π res (shape w) p.1 then R ^ needed π res acc p else 0
  let m := 722181 + cost (search w)
  have h (a : Ω) : R ^ (visit a).work ≤ g (tape a) + (if bad a then 1 else 0) * R ^ m := by
    cases ha : bad a with
    | false =>
      obtain ⟨hg, hw⟩ := good a ha
      simpa [g,hg] using pow_le_pow_right₀ rate_one hw
    | true =>
      have p : 0 ≤ g (tape a) := by
        unfold g
        split
        · exact pow_nonneg (zero_le_one.trans rate_one) _
        · exact le_rfl
      have q : (visit a).work ≤ m := by
        unfold m
        rw [add_comm]
        exact (visit a).work_le
      simp only [if_true,one_mul]
      exact (pow_le_pow_right₀ rate_one q).trans (le_add_of_nonneg_left p)
  refine le_trans ?_ (price π res acc bal hx)
  refine (Finset.expect_le_expect (s := Finset.univ) fun a _ => h a).trans ?_
  rw [expect_add_distrib,uniform g,←expect_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right loss
    (pow_nonneg (zero_le_one.trans rate_one) _))
end transfer

theorem SRequest.moment (price : OwnerPrice w) :
    (𝔼 a : Fresh w, R ^ (billed merkleNodeOf rsd r.good r.anyOffer a).work) ≤
        (S.Sr 0 : ℝ) * R ^ fee w := by
  refine transfer_s merkleNodeOf rsd r.good balanced r.mean price
    (billed merkleNodeOf rsd r.good r.anyOffer) Prod.fst
    (fun p => decide (flawed merkleNodeOf rsd p)) (fun g => ex_fst g) ?_ ?_
  · intro p h
    have nf : ¬ flawed merkleNodeOf rsd p := of_decide_eq_false h
    exact ⟨by by_contra bad; exact nf (.inl bad),
      billed_work merkleNodeOf rsd r.good r.anyOffer p nf⟩
  · simpa only [prob,pr,decide_eq_true_eq] using
      expanded_loss merkleNodeOf share_merkle rsd balanced w

/-- **A fresh strict visit's stage**, against `Plan.Budget.fresh`. -/
theorem SRequest.charge (price : OwnerPrice w) (extra : Fresh w → ℕ)
    (he : ∀ a, extra a ≤ reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    stage (billed merkleNodeOf rsd r.good r.anyOffer) extra
      (fails merkleNodeOf rsd r.good r.anyOffer) s u ≤
      ((S.z w.row * S.fresh u : ℚ) : ℝ) :=
  fresh_charge _ extra _ he (r.moment price) (r.failure w) hs hc hu

#print axioms SRequest.mean
#print axioms failure_s
#print axioms SRequest.failure
#print axioms SRequest.moment
#print axioms SRequest.charge

end
end Uniform2752.StrictGate
