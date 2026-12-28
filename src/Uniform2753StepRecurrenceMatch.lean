import Uniform2754ChainServiceNewRerun

/-!
Statement and proofs; built by the lead before landing.

The 26-level `step` recurrence of the checking script `Uniform2753R3Bills.py` (private repository,
branch `bramcohen/w2-reduction`; constants at
lines 122-127, `step` at 130-138), transcribed in the script's own grouping and with its hand-written literals, and shown
equal to `Uniform2753.Service.Tariff.step` (`Uniform2754ChainServiceNewTariff`) once the parsed data
are put in. Comparison table: `docs/reduction/StepRecurrenceMatch.md`.

* `scriptStep` is the script's `step(j, v, y)`. Its data is passed in: `z` (the script's `z`,
  `e·2^b/10^12` from `ws`), `s` (the script's `s0..s3`, `SR/10^10`) and `q` (the reject
  parameters that feed the script's `rate`).
* `scriptStep_eq` : for every `z s q` and `j v y`, `scriptStep` equals the Lean step's formula
  with the same `z`, `s`, `rate` (`stepForm`). This is pure algebra, so it holds for any sheet;
  `stepForm` is `Tariff.step` with its data abstracted. The strict sheet's
  `Uniform2753.Service.StrictTariff.step` has the same text.
* `scriptStep_tariff` : with the NewTariff data (`Tariff.z`, `newSR`, `newQ`), `scriptStep` equals
  `Tariff.step`.
* `literals` : the script's hand-written constants equal the Lean ones (`ZR`, `acceptance`,
  `wt`, `Z1`, `Z3`, `B`).
* `scriptZ_eq` : the script's `z` (`e·2^b/10^12`) equals `Tariff.z` (`e/10^12·2^b`) at every index.
-/
set_option autoImplicit false

namespace Uniform2753.Service.Tariff.ScriptMatch
open Alt131 (ZR Z1 Z3 B)
open Uniform2754.Signing (acceptance wt)
open Uniform2753.Bridge (newSR newQ)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- The script's `zr`. -/
def zr : ℚ := 1 + 29613885 / 10^13
/-- The script's `acceptance`, with Python `//` as `Nat` division. -/
def acc : ℚ := ((2^81*39*135*255^15*(2^62/255^6)*4379 : ℕ) : ℚ) / 2^256
/-- The script's `wt`. -/
def wtS (i : ℕ) : ℚ :=
  (([960*312, 960*100+32*312, 32*100] : List ℕ).getD i 0 *
    ([745, 820, 828] : List ℕ).getD i 0 : ℕ) / (29*4992*2160 : ℚ)
/-- The script's `rate`, from the reject parameters `q`. -/
def rateS (q : ℕ → ℕ) (i : ℕ) : ℚ :=
  1 / 2^(([19, 23, 28, 34] : List ℕ).getD i 0) + ((q i : ℚ) / 10^7)^14
/-- The script's `z`, from the `ws` rows `(a, b, c, d, e)`. -/
def zS (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : ℚ :=
  let x := ws.getD i (0,0,0,1,0); ((x.2.2.2.2 * 2^x.2.1 : ℕ) : ℚ) / 10^12

/-- The script's `step(j, v, y)`, line by line (`Uniform2753R3Bills.py:130-139`). -/
def scriptStep (z s : ℕ → ℚ) (q : ℕ → ℕ) (j : ℕ) (v y : ℚ) : ℚ :=
  let wl : List ℚ := [z 12, z 13, z 14, 1]
  let f (i : ℕ) := wl.getD i 0 * z (8+i) * rateS q i
  let avg := wtS 0 * z 1 + wtS 1 * z 2 + wtS 2 * z 3
  let mid := s 2*z 5*(s 3*z 6*z 7+f 3*y)+f 2*y
  let fresh := s 0*(s 1*z 4*mid+f 1*y)+f 0*y
  let reused := z 8*(z 9*(mid+z 13*y)+z 12*y)
  zr*((1-acc)*v+acc*((j*6/2160 : ℚ)*v+avg*fresh+
    (j*36/(2160*4992*512) : ℚ)*z 15*reused))

/-- `Tariff.step` with its sheet data abstracted: `z`, `Sr` and the per-layer `rate`. -/
def stepForm (z Sr rate : ℕ → ℚ) (j : ℕ) (v u : ℚ) : ℚ :=
  let sib : ℕ → ℚ := fun l => if l = 3 then 1 else z (12+l)
  let zT (l : ℕ) := z (4+l)
  let zC (l : ℕ) := z (8+l)
  let f (l : ℕ) := sib l * zC l * rate l
  let avg := wt 0*z 1 + wt 1*z 2 + wt 2*z 3
  let fresh := Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u)+f 1*u)+f 0*u
  let reused := zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u+sib 1*u)+sib 0*u)
  ZR*((1-acceptance)*v+acceptance*((j*(6/Z3) : ℚ)*v+avg*fresh+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(z 15*reused)))

/-- The script's literals are the Lean constants. -/
theorem literals :
    zr = ZR ∧ acc = acceptance ∧ (∀ i < 3, wtS i = wt i) ∧ Z1 = 4992 ∧ Z3 = 2160 ∧
    (∀ i < 4, (([19, 23, 28, 34] : List ℕ).getD i 0) = B i) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold acc acceptance; decide +kernel
  · intro i hi; interval_cases i <;> (unfold wtS wt; decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro i hi; interval_cases i <;> rfl

/-- Pure algebra: the script's grouping is the Lean step's, for any sheet data. -/
theorem scriptStep_eq (z s : ℕ → ℚ) (q : ℕ → ℕ) (j : ℕ) (v y : ℚ) :
    scriptStep z s q j v y = stepForm z s (rateS q) j v y := by
  obtain ⟨hzr, hacc, hwt, hZ1, hZ3, _⟩ := literals
  unfold scriptStep stepForm
  simp only [List.getD_cons_zero, List.getD_cons_succ, hzr, hacc, hZ1, hZ3,
    hwt 0 (by norm_num), hwt 1 (by norm_num), hwt 2 (by norm_num),
    if_true, if_false,
    show ((0 : ℕ) = 3) = False from by decide, show ((1 : ℕ) = 3) = False from by decide,
    show ((2 : ℕ) = 3) = False from by decide]
  push_cast
  ring

/-- The script's `rate` with `newQ` is `Uniform2753.Bridge.rate`. -/
theorem rateS_newQ (i : ℕ) (hi : i < 4) : rateS newQ i = Uniform2753.Bridge.rate i := by
  unfold rateS Uniform2753.Bridge.rate
  rw [(literals.2.2.2.2.2) i hi]

/-- `stepForm` reads the rate only at layers `0..3`. -/
theorem stepForm_congr (z s r₁ r₂ : ℕ → ℚ) (h : ∀ i < 4, r₁ i = r₂ i) (j : ℕ) (v u : ℚ) :
    stepForm z s r₁ j v u = stepForm z s r₂ j v u := by
  unfold stepForm
  simp only [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]

/-- The Lean step is `stepForm` at the NewTariff data. -/
theorem step_eq_stepForm (j : ℕ) (v u : ℚ) :
    step j v u = stepForm z Sr Uniform2753.Bridge.rate j v u := rfl

/-- **The script's step, at the NewTariff data, is `Tariff.step`.** -/
theorem scriptStep_tariff (j : ℕ) (v y : ℚ) :
    scriptStep z (fun l => (newSR l : ℚ) / 10^10) newQ j v y = step j v y := by
  rw [scriptStep_eq, step_eq_stepForm]
  exact stepForm_congr z Sr _ _ rateS_newQ j v y

/-- The script's `z` is `Tariff.z`. -/
theorem scriptZ_eq (i : ℕ) : zS ws i = z i := by
  unfold zS z
  push_cast
  ring

#print axioms literals
#print axioms scriptStep_eq
#print axioms scriptStep_tariff
#print axioms scriptZ_eq

end
end Uniform2753.Service.Tariff.ScriptMatch
