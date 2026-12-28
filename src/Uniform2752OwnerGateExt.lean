import Uniform2752OwnerTables
import Uniform2752OwnerStage

/-!
The fresh owner visit at the 2,752 strict row with extended work: the visit's work plus the
completion pass (docs/reduction/FSOwnerCount2752.md, sections 4 and 5). On good tapes the
completion pass makes no calls; on bad tapes the extended work is at most `847545`, and the owner
price pays that through `fee_power` with exponent `4` (`16 * 847545 ≤ 4 * 3744996`).

* `finish_ext`, `price4_ext/5/6`, `ownerPriceExt`: the owner price with the bad-tape exponent
  `847545` in place of `722181 + hard`.
* `transfer_ext`: the work moment for any extended work `W` that is at most `847545` and agrees
  with the priced work on good tapes.
* `SRequest.moment_ext`, `SRequest.charge_ext`: the fresh visit with its completion pass: the stage
  over the physical calls is at most `z w.row * fresh u`.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerGateExt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Alias29.SearchCost Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd share_merkle)
open Uniform2754 Uniform2754.Owner
open Uniform2754.Calls (R rate_one Width Visit Tape Fresh flawed needed shape limits search cost
  billed fails billed_work expanded_loss balanced prob)
open Uniform2752.StrictCalls (S fee reserve upper)
open Uniform2752.StrictGate (OwnerPrice NSs SRequest)
open Uniform2752.OwnerTables (J4 J5 J6 B_eq root4 root5 root6 fee4 fee5 fee6)
open Uniform2752.OwnerStage (OwnerRun secondCap owner_fresh work_max)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

section tables
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)}

/-- `OwnerTables.finish_s` with the bad-tape exponent `847545`. -/
theorem finish_ext {J : Jn} {A : List ℕ} {k : ℕ} {t : Shp} {acc : V → Bool}
    (chk : rtU 18446798701602677371 rate J A A = true)
    (hc : t.cap = J.C) (hk : 2 ≤ k) (hp : Cert π res t k A)
    (hb : Bal fun v => res J.b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt)
    {i n : ℕ} (hi : 4 ≤ i ∧ i ≤ 6) (hn : n < 2^16)
    (ok : (J.R + 2^40 + 1)*10^10 ≤ pwL 18446798701602677371 16 n * 11921100467) :
    Weighted.offered π res ftsWeight acc Owner.z (.join J.b 722181 t t) (k+1) +
      Shortage.bill (2^i) * Owner.z^847545 ≤ (11921100467:ℝ)/10^10 * Owner.z^n := by
  have he := Weighted.offered_rt (C:=722181) chk z1 zS_rate.2 zHi hx hb
    (l:=t) (r:=t) rfl hc.le hp.1.1 hp.1.1
    (show ftsWeight k = 1 by simp [ftsWeight,not_lt.mpr hk]) hp.2.2 hp.2.2
  have hp' : Shortage.bill (2^i) ≤ (rare i : ℝ) := by
    refine (Offer.old_allowance i hi).trans ?_
    unfold rare
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have lo : Shortage.bill (2^i) * Owner.z^847545 ≤ (M : ℝ)/Alias29.SearchCost.S := by
    obtain ⟨_,hr,hm⟩ := margins i (by omega) (by omega)
    have hex : exponent i = 4 := by unfold exponent; rw [if_neg (by omega)]
    rw [hex] at hm
    have hpow : Owner.z ^ 847545 ≤ (2:ℝ)^4 := fee_power (by decide) (by decide)
    exact (mul_le_mul hp' hpow (pow_nonneg (zero_le_one.trans z1) _) (by exact_mod_cast hr)).trans
      (by
        have h := (Rat.cast_le (K:=ℝ)).mpr hm
        push_cast at h
        exact h)
  exact (add_le_add he lo).trans (root_pay (zero_le_one.trans z1) zS_rate.2 hn
    (R:=J.R) (m:=M) (by simpa only [M,Nat.add_assoc] using ok))

variable (π res) (acc : V → Bool) (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = ((Alt131.KH * NSs : ℕ) : ℝ) / Tt)

include hx bal in
theorem price4_ext :
    Weighted.offered π res ftsWeight acc Owner.z shape4 6 +
      Shortage.bill (2^4) * Owner.z^847545 ≤ (11921100467:ℝ)/10^10 * Owner.z^31132 := by
  have h0 := bal 0 (by decide)
  have a4 := start (π:=π) (res:=res) owners4
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a3 := nextLevel (b:=8) (C:=616) rfl (by decide) a4 (bal 8 (by decide)) U4.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U4.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U4.lev1
  have hx' : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J4.B : ℝ) / Tt := by rw [hx, B_eq.1]
  exact finish_ext (J:=J4) (i:=4) (n:=31132) root4 rfl (by decide) a1
    (bal 7 (by decide)) hx' (by decide) (by decide) fee4

include hx bal in
theorem price5_ext :
    Weighted.offered π res ftsWeight acc Owner.z shape5 7 +
      Shortage.bill (2^5) * Owner.z^847545 ≤ (11921100467:ℝ)/10^10 * Owner.z^34612 := by
  have h0 := bal 0 (by decide)
  have a5 := start (π:=π) (res:=res) owners5
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a4 := nextLevel (b:=8) (C:=274) rfl (by decide) a5 (bal 8 (by decide)) U5.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) U5.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U5.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U5.lev1
  have hx' : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J5.B : ℝ) / Tt := by rw [hx, B_eq.2.1]
  exact finish_ext (J:=J5) (i:=5) (n:=34612) root5 rfl (by decide) a1
    (bal 7 (by decide)) hx' (by decide) (by decide) fee5

include hx bal in
theorem price6_ext :
    Weighted.offered π res ftsWeight acc Owner.z shape6 8 +
      Shortage.bill (2^6) * Owner.z^847545 ≤ (11921100467:ℝ)/10^10 * Owner.z^45472 := by
  have h0 := bal 0 (by decide)
  have a6 := start (π:=π) (res:=res) owners6
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a5 := nextLevel (b:=8) (C:=211) rfl (by decide) a6 (bal 8 (by decide)) U6.lev5
  have a4 := nextLevel (b:=4) (C:=77) rfl (by decide) a5 (bal 4 (by decide)) U6.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) U6.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U6.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U6.lev1
  have hx' : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J6.B : ℝ) / Tt := by rw [hx, B_eq.2.2]
  exact finish_ext (J:=J6) (i:=6) (n:=45472) root6 rfl (by decide) a1
    (bal 7 (by decide)) hx' (by decide) (by decide) fee6
end tables

/-- The owner price with the bad-tape exponent `847545`. -/
def OwnerPriceExt (w : Width) : Prop :=
  ∀ {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Nonempty V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool),
    (∀ b ≤ 9, Bal fun v => res b (π v)) →
    (𝔼 v, if acc v then (1 : ℝ) else 0) = ((Alt131.KH * NSs : ℕ) : ℝ) / Tt →
    Weighted.offered π res Owner.ftsWeight acc R (shape w) (limits w).length +
      Shortage.bill w.owners * R ^ 847545 ≤ (S.Sr 0 : ℝ) * R ^ fee w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem ownerPriceExt (w : Width) : OwnerPriceExt w := by
  intro N V _ _ _ _ _ π res acc bal hx
  have sr : (S.Sr 0 : ℝ) = (11921100467 : ℝ) / 10^10 := by
    unfold Uniform2752.Service.TariffRerun.Sheet.Sr
    norm_num [Uniform2752.Service.TariffRerun.Strict2752.strict2752, Uniform2752.Bridge.strict]
  rw [sr]
  cases w with
  | w16 => exact price4_ext π res acc bal hx
  | w32 => exact price5_ext π res acc bal hx
  | w64 => exact price6_ext π res acc bal hx

section transfer
variable {w : Width} {N V Ω : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype Ω] (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = ((Alt131.KH * NSs : ℕ) : ℝ) / Tt)

include bal hx in
/-- The work moment for an extended work `W`: priced on good tapes, at most `847545` on all. -/
theorem transfer_ext (price : OwnerPriceExt w) (W : Ω → ℕ) (tape : Ω → Tape N V w)
    (bad : Ω → Bool)
    (uniform : ∀ g : Tape N V w → ℝ, (𝔼 a, g (tape a)) = 𝔼 p, g p)
    (good : ∀ a, bad a = false →
      Goodn π res (shape w) (tape a).1 ∧ W a ≤ needed π res acc (tape a))
    (cap : ∀ a, W a ≤ 847545)
    (loss : (𝔼 a, if bad a then (1 : ℝ) else 0) ≤ Shortage.bill w.owners) :
    (𝔼 a, R ^ W a) ≤ (S.Sr 0 : ℝ) * R ^ fee w := by
  let g : Tape N V w → ℝ := fun p =>
    if Goodn π res (shape w) p.1 then R ^ needed π res acc p else 0
  have h (a : Ω) : R ^ W a ≤ g (tape a) + (if bad a then 1 else 0) * R ^ 847545 := by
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
      simp only [if_true,one_mul]
      exact (pow_le_pow_right₀ rate_one (cap a)).trans (le_add_of_nonneg_left p)
  refine le_trans ?_ (price π res acc bal hx)
  refine (Finset.expect_le_expect (s := Finset.univ) fun a _ => h a).trans ?_
  rw [expect_add_distrib,uniform g,←expect_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right loss
    (pow_nonneg (zero_le_one.trans rate_one) _))
end transfer

section gate
variable (r : SRequest) {w : Width}

/-- The work moment of a fresh visit with a completion pass that is empty on good tapes. -/
theorem SRequest.moment_ext (second : Fresh w → ℕ) (hsec : ∀ a, second a ≤ secondCap w)
    (hgood : ∀ a, ¬ flawed merkleNodeOf rsd a → second a = 0) :
    (𝔼 a : Fresh w, R ^ ((billed merkleNodeOf rsd r.good r.anyOffer a).work + second a)) ≤
        (S.Sr 0 : ℝ) * R ^ fee w := by
  refine transfer_ext merkleNodeOf rsd r.good balanced r.mean (ownerPriceExt w)
    (fun a => (billed merkleNodeOf rsd r.good r.anyOffer a).work + second a) Prod.fst
    (fun p => decide (flawed merkleNodeOf rsd p)) (fun g => ex_fst g) ?_ ?_ ?_
  · intro p h
    have nf : ¬ flawed merkleNodeOf rsd p := of_decide_eq_false h
    refine ⟨by by_contra bad; exact nf (.inl bad),?_⟩
    rw [hgood p nf,add_zero]
    exact billed_work merkleNodeOf rsd r.good r.anyOffer p nf
  · intro a
    have := (billed merkleNodeOf rsd r.good r.anyOffer a).work_le
    have := hsec a
    have := work_max w
    omega
  · simpa only [prob,pr,decide_eq_true_eq] using
      expanded_loss merkleNodeOf share_merkle rsd balanced w

/-- **A fresh strict visit with its completion pass**: the stage over the physical calls. -/
theorem SRequest.charge_ext (run : Fresh w → OwnerRun w)
    (hv : ∀ a, (run a).v = billed merkleNodeOf rsd r.good r.anyOffer a)
    (hgood : ∀ a, ¬ flawed merkleNodeOf rsd a → (run a).second = 0)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hsu : s ≤ (upper u : ℝ)) (hu : 0 ≤ u) :
    (𝔼 a, if fails merkleNodeOf rsd r.good r.anyOffer a
      then R ^ ((run a).physical + Alt131.sibC 0) * u else R ^ (run a).physical * s) ≤
      ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  refine owner_fresh (fun a => (run a).physical) (fun a => (run a).work)
    (fails merkleNodeOf rsd r.good r.anyOffer) w (fun a => (run a).padded)
    (fun a => (run a).fail_cap) ?_ (r.failure w) hs hsu hu
  have e : ∀ a, (run a).work = (billed merkleNodeOf rsd r.good r.anyOffer a).work + (run a).second :=
    fun a => by rw [Uniform2752.OwnerStage.OwnerRun.work, hv a]
  simp only [e]
  exact SRequest.moment_ext r (fun a => (run a).second) (fun a => (run a).bounded) hgood
end gate

#print axioms finish_ext
#print axioms ownerPriceExt
#print axioms transfer_ext
#print axioms SRequest.moment_ext
#print axioms SRequest.charge_ext

end
end Uniform2752.OwnerGateExt
