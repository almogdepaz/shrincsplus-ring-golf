import Uniform2754Search
import Uniform2752PriceTables
import Uniform2752StrictGate

/-!
The owner search price at the 2,752 strict row: `Uniform2752.StrictGate.OwnerPrice w` for the three
widths. The owner trees and their lower levels are the 2,754 ones (`Uniform2754.U4/U5/U6`: `lev*`,
`v1`); only the top offer changes. Its acceptance is the strict one (`KH * NS 0`, with the strict
`NS 0`), and the offer price is the strict `Sr 0 = 1.1921100467`.

* `J4, J5, J6`: the root bills `billU4/5/6` of `Uniform2752PriceTables`.
* `B_eq`: their accepted share is `KH * NSs`.
* `root4/5/6`: `rtU` passes on the 2,754 level lists `full 200 v1`.
* `fee4/5/6`: the fees `31132, 34612, 45472` pay the root at `Sr 0 = 11921100467 / 10^10`;
  `fee4/5/6_least`: one less fails.
* `finish_s`: `Uniform2754.Owner.finish` at the strict `Sr 0`.
* `ownerPrice : ∀ w, OwnerPrice w`.
-/
set_option autoImplicit false

namespace Uniform2752.OwnerTables
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Alias29.SearchCost Finset BigOperators
open Uniform2754 Uniform2754.Owner
open Uniform2752.PriceTables (billU4 billU5 billU6)
open Uniform2752.StrictGate (OwnerPrice NSs)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def ofBill (x : Uniform2752.PriceTables.Bill) : Jn := ⟨x.b, x.C, x.B, x.yn, x.yu, x.E0, x.E1, x.R0, x.R⟩

def J4 : Jn := ofBill billU4
def J5 : Jn := ofBill billU5
def J6 : Jn := ofBill billU6

theorem B_eq : J4.B = Alt131.KH * NSs ∧ J5.B = Alt131.KH * NSs ∧ J6.B = Alt131.KH * NSs := by
  decide +kernel

theorem shape_eq : J4.b = 7 ∧ J4.C = 9667 ∧ J5.b = 7 ∧ J5.C = 9667 ∧ J6.b = 7 ∧ J6.C = 9667 := by
  decide +kernel

theorem root4 : rtU 18446798701602677371 18446798701602677395 J4 (full 200 U4.v1) (full 200 U4.v1) = true := by
  decide +kernel
theorem root5 : rtU 18446798701602677371 18446798701602677395 J5 (full 200 U5.v1) (full 200 U5.v1) = true := by
  decide +kernel
theorem root6 : rtU 18446798701602677371 18446798701602677395 J6 (full 200 U6.v1) (full 200 U6.v1) = true := by
  decide +kernel

theorem fee4 : (J4.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 31132 * 11921100467 := by
  decide +kernel
theorem fee5 : (J5.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 34612 * 11921100467 := by
  decide +kernel
theorem fee6 : (J6.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 45472 * 11921100467 := by
  decide +kernel

theorem fee4_least : ¬ (J4.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 31131 * 11921100467 := by
  decide +kernel
theorem fee5_least : ¬ (J5.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 34611 * 11921100467 := by
  decide +kernel
theorem fee6_least : ¬ (J6.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 45471 * 11921100467 := by
  decide +kernel

#print axioms B_eq
#print axioms root4
#print axioms root5
#print axioms root6
#print axioms fee4
#print axioms fee5
#print axioms fee6

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)}

/-- `Uniform2754.Owner.finish` with the strict offer price `Sr 0 = 11921100467 / 10^10`. -/
theorem finish_s {J : Jn} {A : List ℕ} {k : ℕ} {t : Shp} {acc : V → Bool}
    (chk : rtU 18446798701602677371 rate J A A = true)
    (hc : t.cap = J.C) (hk : 2 ≤ k) (hp : Cert π res t k A)
    (hb : Bal fun v => res J.b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt)
    {i n hard : ℕ} (hi : 4 ≤ i ∧ i ≤ 6) (hd : hard ≤ 82234) (hn : n < 2^16)
    (ok : (J.R + 2^40 + 1)*10^10 ≤ pwL 18446798701602677371 16 n * 11921100467) :
    Weighted.offered π res ftsWeight acc Owner.z (.join J.b 722181 t t) (k+1) +
      Shortage.bill (2^i) * Owner.z^(722181+hard) ≤ (11921100467:ℝ)/10^10 * Owner.z^n := by
  have he := Weighted.offered_rt (C:=722181) chk z1 zS_rate.2 zHi hx hb
    (l:=t) (r:=t) rfl hc.le hp.1.1 hp.1.1
    (show ftsWeight k = 1 by simp [ftsWeight,not_lt.mpr hk]) hp.2.2 hp.2.2
  have hcharge : 722181 + hard ≤ charge i := by
    rw [charge,if_neg (by omega)]
    exact (Nat.add_le_add_left hd _).trans (by decide)
  have hp' : Shortage.bill (2^i) ≤ (rare i : ℝ) := by
    refine (Offer.old_allowance i hi).trans ?_
    unfold rare
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have lo := rare_bound (i:=i) (by omega) (by omega) hcharge hp'
  exact (add_le_add he lo).trans (root_pay (zero_le_one.trans z1) zS_rate.2 hn
    (R:=J.R) (m:=M) (by simpa only [M,Nat.add_assoc] using ok))

variable (π res) (acc : V → Bool) (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = ((Alt131.KH * NSs : ℕ) : ℝ) / Tt)

include hx bal in
theorem price4_s :
    Weighted.offered π res ftsWeight acc Owner.z shape4 6 +
      Shortage.bill (2^4) * Owner.z^(722181+56890) ≤ (11921100467:ℝ)/10^10 * Owner.z^31132 := by
  have h0 := bal 0 (by decide)
  have a4 := start (π:=π) (res:=res) owners4
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a3 := nextLevel (b:=8) (C:=616) rfl (by decide) a4 (bal 8 (by decide)) U4.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U4.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U4.lev1
  have hx' : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J4.B : ℝ) / Tt := by rw [hx, B_eq.1]
  exact finish_s (J:=J4) (i:=4) (hard:=56890) (n:=31132) root4 rfl (by decide) a1
    (bal 7 (by decide)) hx' (by decide) (by decide) (by decide) fee4

include hx bal in
theorem price5_s :
    Weighted.offered π res ftsWeight acc Owner.z shape5 7 +
      Shortage.bill (2^5) * Owner.z^(722181+63258) ≤ (11921100467:ℝ)/10^10 * Owner.z^34612 := by
  have h0 := bal 0 (by decide)
  have a5 := start (π:=π) (res:=res) owners5
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a4 := nextLevel (b:=8) (C:=274) rfl (by decide) a5 (bal 8 (by decide)) U5.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) U5.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U5.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U5.lev1
  have hx' : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J5.B : ℝ) / Tt := by rw [hx, B_eq.2.1]
  exact finish_s (J:=J5) (i:=5) (hard:=63258) (n:=34612) root5 rfl (by decide) a1
    (bal 7 (by decide)) hx' (by decide) (by decide) (by decide) fee5

include hx bal in
theorem price6_s :
    Weighted.offered π res ftsWeight acc Owner.z shape6 8 +
      Shortage.bill (2^6) * Owner.z^(722181+82234) ≤ (11921100467:ℝ)/10^10 * Owner.z^45472 := by
  have h0 := bal 0 (by decide)
  have a6 := start (π:=π) (res:=res) owners6
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a5 := nextLevel (b:=8) (C:=211) rfl (by decide) a6 (bal 8 (by decide)) U6.lev5
  have a4 := nextLevel (b:=4) (C:=77) rfl (by decide) a5 (bal 4 (by decide)) U6.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) U6.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) U6.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) U6.lev1
  have hx' : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J6.B : ℝ) / Tt := by rw [hx, B_eq.2.2]
  exact finish_s (J:=J6) (i:=6) (hard:=82234) (n:=45472) root6 rfl (by decide) a1
    (bal 7 (by decide)) hx' (by decide) (by decide) (by decide) fee6

end

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
/-- **The owner price at the strict row**, for every width. -/
theorem ownerPrice (w : Uniform2754.Calls.Width) : OwnerPrice w := by
  intro N V _ _ _ _ _ π res acc bal hx
  have sr : (Uniform2752.StrictCalls.S.Sr 0 : ℝ) = (11921100467 : ℝ) / 10^10 := by
    unfold Uniform2752.Service.TariffRerun.Sheet.Sr
    norm_num [Uniform2752.Service.TariffRerun.Strict2752.strict2752, Uniform2752.Bridge.strict]
  rw [sr]
  cases w with
  | w16 => exact price4_s π res acc bal hx
  | w32 => exact price5_s π res acc bal hx
  | w64 => exact price6_s π res acc bal hx

#print axioms finish_s
#print axioms price4_s
#print axioms ownerPrice

end Uniform2752.OwnerTables
