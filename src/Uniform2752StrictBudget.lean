import Uniform2752StrictWire
import Uniform2752ReqImagesStateAPI
import Uniform2752DigestStep

/-!
The per-attempt charges `Plan.Budget` of `Uniform2752DigestStep`, from the owner visit, as the
frame part of `Uniform2754CallsCensus` (`Start`, `Repeat`, `start_le`, `repeat_le`, `assemble`) at
the 2,752 strict row. A plan's attempt answer is a packet table `t` and the rest `y`; the cost
bounds are conditional on the table.

* `Start p a w u`: a fresh attempt is the strict stateful image visit at some place `q`, with unread
  bases and requests, at most `96` extra calls per table, and the remaining fresh stages `s ≤ upper u`.
* `Repeat p a u`: an old attempt is a visit with at most `96` extra calls, then `afterOld u`.
* `start_le`, `repeat_le`: the two cost bounds of `Plan.Budget`.
* `assemble`: `Start` on fresh frames and `Repeat` on old frames give `strict2752.Law p.frame j`.
* `remaining`: the strict run leaves `R^3349798` of the signing budget.

What stays open is that the 2,752 signer's attempts are of these forms (`Start`, `Repeat`), with the
FS reserve `96`.
-/
set_option autoImplicit false

namespace Uniform2752.StrictBudget
open Uniform2754.Calls (R Width Visit)
open Uniform2754.Calls.Wire (Table Unread Bases payment)
open Uniform2752Req.Calls.Wire.Opening (statefulVisit statefulFail)
open Uniform2754.Calls.Digest (Mode)
open Uniform2752.DigestStep (Plan mode)
open Uniform2752.StrictCalls (S reserve upper afterOld reused_eq)
open Uniform2752.StrictWire (SReq statePrice_s)
open Uniform2752.Service.TariffRerun (Sheet)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
set_option maxHeartbeats 800000

variable {H Ω : Type} [Fintype Ω] [Nonempty Ω]

namespace Plan
variable (p : Plan H (Table × Ω))

def perTable (a : BitVec 256) (u : ℚ) (t : Table) :=
  𝔼 y, (p.play a (t,y)).pay (fun _ => u)

def Start (a : BitVec 256) (w : Width) (u : ℚ) :=
  ∃ (q : Uniform2754.Calls.Wire.Place) (x : Table → Bases) (r : Table → SReq)
      (extra : Table → ℕ) (s : ℝ),
    Unread w q x ∧ Unread w q r ∧ (∀ t, extra t ≤ reserve) ∧
    0 ≤ s ∧ s ≤ (upper u : ℝ) ∧
    ∀ t, perTable p a u t ≤
      payment (statefulVisit w q x r t) (extra t) (statefulFail w q x r t) s u

def Repeat (a : BitVec 256) (u : ℚ) :=
  ∃ (w : Width) (v : Table → Visit w) (extra : Table → ℕ),
    (∀ t, extra t ≤ reserve) ∧
    ∀ t, perTable p a u t ≤ R ^ ((v t).calls + extra t) * (afterOld u : ℝ)

omit [Nonempty Ω] in
theorem start_le {a : BitVec 256} {w : Width} {u : ℚ} (hu : 0 ≤ u) (b : Start p a w u) :
    p.cost u a ≤ ((S.z w.row * S.fresh u : ℚ) : ℝ) := by
  obtain ⟨q,x,r,extra,s,hx,hr,he,hs,hc,h⟩ := b
  rw [Plan.cost,ex_prod]
  refine (ex_le_ex (fun t => h t)).trans ?_
  simpa only [statefulVisit,statefulFail] using statePrice_s w q x r hx hr extra he hs hc hu

omit [Nonempty Ω] in
theorem repeat_le {a : BitVec 256} {u : ℚ} (hu : 0 ≤ afterOld u) (b : Repeat p a u) :
    p.cost u a ≤ ((S.z 15 * S.reused u : ℚ) : ℝ) := by
  obtain ⟨w,v,extra,he,h⟩ := b
  rw [Plan.cost,ex_prod]
  refine ex_le_const fun t => (h t).trans ?_
  have g := mul_le_mul_of_nonneg_right (Uniform2752.StrictCalls.Visit.repeat_le (v t) (he t))
    (Rat.cast_nonneg.mpr hu)
  rw [reused_eq,←mul_assoc,Rat.cast_mul,Rat.cast_mul]
  exact g

theorem afterOld_nonneg : ∀ i < 26, 0 ≤ afterOld (strict2752.Uq (i+1)) := by decide +kernel

theorem assemble {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (hf : ∀ a w, mode p.mark p.past a = .fresh w → Start p a w (strict2752.Uq (j+1)))
    (ho : ∀ a, mode p.mark p.past a = .old → Repeat p a (strict2752.Uq (j+1))) :
    strict2752.Law p.frame j := by
  have hu : 0 ≤ strict2752.Uq (j+1) :=
    zero_le_one.trans (Uniform2752.StrictCalls.valid.2.1 _ (by omega))
  exact p.law hj len ⟨fun a w e => start_le p hu (hf a w e),
    fun a e => repeat_le p (afterOld_nonneg j hj) (ho a e)⟩

#print axioms start_le
#print axioms repeat_le
#print axioms assemble
end Plan

/-- **The strict run leaves `R^3349798`**, for plans whose fresh attempts are strict image visits
and whose old attempts are repeated visits, each with at most `96` extra calls. -/
theorem remaining (plans : ℕ → ℕ → H → Plan H (Table × Ω))
    (len : ∀ n j h, (plans n j h).past.length = j)
    (hf : ∀ n j h, j < 26 → ∀ a w,
      mode (plans n j h).mark (plans n j h).past a = .fresh w →
      Plan.Start (plans n j h) a w (strict2752.Uq (j+1)))
    (ho : ∀ n j h, j < 26 → ∀ a,
      mode (plans n j h).mark (plans n j h).past a = .old →
      Plan.Repeat (plans n j h) a (strict2752.Uq (j+1)))
    (n : ℕ) (h : H) :
    R * Uniform2754.Calls.Retry.run (fun n j h => (plans n j h).frame) n 0 h ≤
      R ^ (3349798:ℕ) :=
  Uniform2752.Service.TariffRerun.Strict2752.remaining _
    (fun n j h hj => Plan.assemble (plans n j h) hj (len n j h) (hf n j h hj) (ho n j h hj)) n h

#print axioms remaining

end
end Uniform2752.StrictBudget
