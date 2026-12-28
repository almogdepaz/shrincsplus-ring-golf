import Uniform2754IncompleteGridRoot
import Uniform2754IncompletePathData

/-! Kernel-cheap forms of the root grid and the path rate. `gridFast` is the
root grid with `up` read from the integer search `GridCalc.root` whenever its
`valid` check passes, and `gridFast = Terminal.grid` (`GridRoot.root_eq`).
`rateFast` is `rate` with the path value read from the stored tables of
`IncompletePathData` (loads 4 to 28), and `rateFast = rate`. Rewriting with
these lets `decide +kernel` evaluate wave, terminal, chord and area terms
without the rational root computation or the path recursion. -/
namespace Uniform2754.IncompleteRows
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

def upFast (n : ℕ) (x : ℚ≥0) : ℚ≥0 :=
  if 0 < n ∧ 0 < x.den ∧ GridCalc.valid n x.num x.den = true then
    GridCalc.amount (GridCalc.root n x.num x.den)
  else Terminal.grid.up n x

theorem upFast_eq (n : ℕ) (x : ℚ≥0) : upFast n x = Terminal.grid.up n x := by
  unfold upFast
  split
  · rename_i h
    rw [← GridCalc.root_eq n x.num x.den h.1 h.2.1 h.2.2, NNRat.num_div_den]
  · rfl

def gridFast : Roots := ⟨upFast, fun n x hn => by rw [upFast_eq]; exact Terminal.grid.sound n x hn⟩

theorem Roots.ext' {R S : Roots} (h : R.up = S.up) : R = S := by
  cases R; cases S; cases h; rfl

theorem gridFast_eq : gridFast = Terminal.grid :=
  Roots.ext' (funext fun n => funext fun x => upFast_eq n x)

/-- The stored path values, loads 4 to 28. -/
def pathTable (q t : ℕ) : IncompletePath.Qp :=
  match q with
  | 4 => Uniform2754.IncompletePathData.PL4.getD (t-1) (0,1)
  | 5 => Uniform2754.IncompletePathData.PL5.getD (t-1) (0,1)
  | 6 => Uniform2754.IncompletePathData.PL6.getD (t-1) (0,1)
  | 7 => Uniform2754.IncompletePathData.PL7.getD (t-1) (0,1)
  | 8 => Uniform2754.IncompletePathData.PL8.getD (t-1) (0,1)
  | 9 => Uniform2754.IncompletePathData.PL9.getD (t-1) (0,1)
  | 10 => Uniform2754.IncompletePathData.PL10.getD (t-1) (0,1)
  | 11 => Uniform2754.IncompletePathData.PL11.getD (t-1) (0,1)
  | 12 => Uniform2754.IncompletePathData.PL12.getD (t-1) (0,1)
  | 13 => Uniform2754.IncompletePathData.PL13.getD (t-1) (0,1)
  | 14 => Uniform2754.IncompletePathData.PL14.getD (t-1) (0,1)
  | 15 => Uniform2754.IncompletePathData.PL15.getD (t-1) (0,1)
  | 16 => Uniform2754.IncompletePathData.PL16.getD (t-1) (0,1)
  | 17 => Uniform2754.IncompletePathData.PL17.getD (t-1) (0,1)
  | 18 => Uniform2754.IncompletePathData.PL18.getD (t-1) (0,1)
  | 19 => Uniform2754.IncompletePathData.PL19.getD (t-1) (0,1)
  | 20 => Uniform2754.IncompletePathData.PL20.getD (t-1) (0,1)
  | 21 => Uniform2754.IncompletePathData.PL21.getD (t-1) (0,1)
  | 22 => Uniform2754.IncompletePathData.PL22.getD (t-1) (0,1)
  | 23 => Uniform2754.IncompletePathData.PL23.getD (t-1) (0,1)
  | 24 => Uniform2754.IncompletePathData.PL24.getD (t-1) (0,1)
  | 25 => Uniform2754.IncompletePathData.PL25.getD (t-1) (0,1)
  | 26 => Uniform2754.IncompletePathData.PL26.getD (t-1) (0,1)
  | 27 => Uniform2754.IncompletePathData.PL27.getD (t-1) (0,1)
  | 28 => Uniform2754.IncompletePathData.PL28.getD (t-1) (0,1)
  | _ => IncompletePath.path q t

theorem pathTable_eq (q t : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28) :
    IncompletePath.path q t = pathTable q t := by
  interval_cases q
  · exact Uniform2754.IncompletePathData.path_4 t
  · exact Uniform2754.IncompletePathData.path_5 t
  · exact Uniform2754.IncompletePathData.path_6 t
  · exact Uniform2754.IncompletePathData.path_7 t
  · exact Uniform2754.IncompletePathData.path_8 t
  · exact Uniform2754.IncompletePathData.path_9 t
  · exact Uniform2754.IncompletePathData.path_10 t
  · exact Uniform2754.IncompletePathData.path_11 t
  · exact Uniform2754.IncompletePathData.path_12 t
  · exact Uniform2754.IncompletePathData.path_13 t
  · exact Uniform2754.IncompletePathData.path_14 t
  · exact Uniform2754.IncompletePathData.path_15 t
  · exact Uniform2754.IncompletePathData.path_16 t
  · exact Uniform2754.IncompletePathData.path_17 t
  · exact Uniform2754.IncompletePathData.path_18 t
  · exact Uniform2754.IncompletePathData.path_19 t
  · exact Uniform2754.IncompletePathData.path_20 t
  · exact Uniform2754.IncompletePathData.path_21 t
  · exact Uniform2754.IncompletePathData.path_22 t
  · exact Uniform2754.IncompletePathData.path_23 t
  · exact Uniform2754.IncompletePathData.path_24 t
  · exact Uniform2754.IncompletePathData.path_25 t
  · exact Uniform2754.IncompletePathData.path_26 t
  · exact Uniform2754.IncompletePathData.path_27 t
  · exact Uniform2754.IncompletePathData.path_28 t

def rateFast (W : Windows) (R : Roots) (rho : ℕ → ℚ≥0) (q t r : ℕ) : Route → ℚ≥0
  | .path =>
    let v := pathTable q t
    if r = 0 then (v.1 : ℚ≥0) / v.2 else 0
  | .cut b =>
    let a := t+22-b
    let ph := projection W q b t
    ((ph.1 : ℚ≥0) / 2^ph.2) / 2^((b-(t+22))*(r-1)) *
      chord R r (fun e => if b = 28 then wave R q a e r [32,28]
        else if b = 32 then wave R q a e r [32]
        else terminal R rho q b a e r)

theorem rateFast_eq (W : Windows) (R : Roots) (rho : ℕ → ℚ≥0) (q t r : ℕ)
    (lo : 4 ≤ q) (hi : q ≤ 28) (v : Route) :
    rate W R rho q t r v = rateFast W R rho q t r v := by
  cases v with
  | path => simp only [rate, rateFast, pathTable_eq q t lo hi]
  | cut b => rfl

#print axioms gridFast_eq
#print axioms pathTable_eq
#print axioms rateFast_eq
end
end Uniform2754.IncompleteRows
