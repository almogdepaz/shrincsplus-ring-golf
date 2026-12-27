import Uniform2754HighEndpointCensusRow
import Uniform2754LatePrefixBound
import Uniform2754LatePrefixMass
import Uniform2754HighSourceTop

/-!
# Prefix fold (2): the census row is bounded by the folded prefix moments

Paper: docs/reduction/Uniform2754WorkerThreePrefixFold.md (refereed), equation (2) in §1, proof in §6:
for κ ∈ {0,1,2}, 29 ≤ n ≤ 77, 26 ≤ j ≤ 43 and 0 ≤ d ≤ n,
`Full.censusRow κ hn hj d ≤ Load.unitCap κ · moments(n,Y⁺)[d]`.

* `censusRow_le_numerator` (§6, first display): `censusRow ≤ unitCap · foldMoments N`, where
  `N p = numerator rankPrice (prefixRow k n j) p` (`numerators`). This is `census_le_prefix_general`
  (Uniform2754LatePrefixBound 33) with `prefixMass` (Uniform2754LatePrefixMass 14), applied termwise
  in `censusRow = Σ_p census p · quote p d` (`total`, ProfileMass; the factor 2 cancels).
* `quote_le_top` (§6, "positionwise by those for (n,3,1)"): every profile of `grid n` has its quote
  at most that of `topProfile n = (n,3,1)`, since `grid n` has `high ≤ 3`, `mid ≤ 1` and rates
  are compared position by position in `orderedCost`. Proved here, with no hypothesis beyond `4 ≤ n`.
* `prefix_fold` (equation (2)): with `Y⁺ = inflate Y E n` (`2E` added at `(n,3,1)`, the note's
  `inflate`). The one numeric input of (1) is the named hypothesis `miss`:
  `Σ_{p ∈ grid n} max (N p − Y p) 0 ≤ 2E`. This is the weaker form of (1): it drops `Y ≤ N`,
  since an entry with `Y p > N p` only helps. It is the output of the external evaluator and
  driver (no machine proof, note §7). `prefix_fold_row` is (2) on the stated range.
  There, `degreeScale = 1` (`scaleLate`), so `foldMoments` uses the plain coefficients `coeff n d`
  (`quote_eq_coeff`), which are the note's `Vπ(d)`.
* `moments` (the note's polynomial loop) is `foldMoments`, which divides by 2^256 once and includes
  `unitCap` exactly once, on the outside.

Joint satisfiability: `miss` holds with `Y := numerators k n j` and `E := 0` (each max is 0), which
is the note's cut-0 case `E = 0`, `Y = N`. The other hypotheses are ranges.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The prefix numerator `N[π]` of the note, as a rational. -/
def numerators (k : Fin 3) (n j : ℕ) (p : Profile) : ℚ :=
  (Alive.Prefix.numerator Alive.Prefix.rankPrice (Alive.prefixRow k n j) p.recent p.high p.mid : ℚ)

/-- The folded moments `moments(n,Y)[d]` without `unitCap`: `Σ_π Y π · Vπ(d) / 2^256`. -/
def foldMoments (k : Fin 3) (n j : ℕ) (Y : Profile → ℚ) (d : ℕ) : ℚ :=
  ∑ p ∈ grid n, Y p * p.quote k n j d / 2^256

/-- The last profile `(n,3,1)`. -/
def topProfile (n : ℕ) : Profile := ⟨n, 3, 1⟩

/-- The note's `inflate`: `2E` added at `(n,3,1)`. -/
def inflate (Y : Profile → ℚ) (E : ℚ) (n : ℕ) (p : Profile) : ℚ :=
  Y p + if p = topProfile n then 2*E else 0

theorem censusRow_le_numerator (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j)
    (d : ℕ) :
    censusRow k hn hj d ≤ Load.unitCap k * foldMoments k n j (numerators k n j) d := by
  unfold censusRow total foldMoments
  rw [sum_div, mul_sum]
  refine sum_le_sum fun p _ => ?_
  have h := Alive.census_le_prefix_general k hn hj lo p
  unfold Alive.prefixMass at h
  have q := p.quoteNN k n j d
  calc census k hn hj p * (2 * p.quote k n j d) / 2 = census k hn hj p * p.quote k n j d := by ring
    _ ≤ (Load.unitCap k * ((Alive.Prefix.numerator Alive.Prefix.rankPrice (Alive.prefixRow k n j)
          p.recent p.high p.mid : ℚ) / 2^256)) * p.quote k n j d := mul_le_mul_of_nonneg_right h q
    _ = _ := by unfold numerators; ring

theorem top_mem (n : ℕ) : topProfile n ∈ grid n := by
  unfold grid topProfile
  exact mem_image.mpr ⟨(n, 3, 1), by simp, rfl⟩

theorem rate_le_top {p : Profile} {n : ℕ} (hp : p ∈ grid n) (h4 : 4 ≤ n) {i : ℕ} (hi : i < n) :
    p.rate i ≤ (topProfile n).rate i := by
  unfold grid at hp
  obtain ⟨⟨a, h, z⟩, hm, rfl⟩ := mem_image.mp hp
  simp only [mem_product, mem_range] at hm
  obtain ⟨-, hh, hz⟩ := hm
  unfold Profile.rate topProfile
  dsimp only
  split_ifs <;> (try norm_num) <;> omega

theorem coeff_le_top {p : Profile} {n : ℕ} (hp : p ∈ grid n) (h4 : 4 ≤ n) (d : ℕ) :
    p.coeff n d ≤ (topProfile n).coeff n d := by
  rw [← p.evaluate, ← (topProfile n).evaluate, orderedCost, orderedCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold subsetCost
  refine sum_le_sum fun t ht => prod_le_prod (fun a _ => ?_) (fun a ha => ?_)
  · unfold Profile.rate; split_ifs <;> norm_num
  · have : a < n := mem_range.mp ((mem_powersetCard.mp ht).1 ha)
    exact div_le_div_of_nonneg_right (rate_le_top hp h4 this) (by norm_num)

theorem quote_le_top {p : Profile} (k : Fin 3) {n : ℕ} (j : ℕ) (hp : p ∈ grid n) (h4 : 4 ≤ n)
    (d : ℕ) : p.quote k n j d ≤ (topProfile n).quote k n j d := by
  unfold Profile.quote
  exact mul_le_mul_of_nonneg_right (coeff_le_top hp h4 d)
    (pow_nonneg (le_trans zero_le_one (le_max_left ..)) _)

/-- Moving the missing mass to `(n,3,1)` can only raise the folded moments. -/
theorem fold_le_inflate (k : Fin 3) {n j : ℕ} (h4 : 4 ≤ n) (N Y : Profile → ℚ) (E : ℚ)
    (miss : ∑ p ∈ grid n, max (N p - Y p) 0 ≤ 2*E) (d : ℕ) :
    foldMoments k n j N d ≤ foldMoments k n j (inflate Y E n) d := by
  unfold foldMoments
  rw [← sum_div, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have qt := (topProfile n).quoteNN k n j d
  have step : ∀ p ∈ grid n, N p * p.quote k n j d ≤
      Y p * p.quote k n j d + max (N p - Y p) 0 * (topProfile n).quote k n j d := by
    intro p hp
    have q := p.quoteNN k n j d
    have le := quote_le_top k j hp h4 d
    have m0 : 0 ≤ max (N p - Y p) 0 := le_max_right _ _
    have m1 : N p - Y p ≤ max (N p - Y p) 0 := le_max_left _ _
    nlinarith
  have up : ∑ p ∈ grid n, inflate Y E n p * p.quote k n j d =
      ∑ p ∈ grid n, Y p * p.quote k n j d + 2*E * (topProfile n).quote k n j d := by
    simp only [inflate, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', if_pos (top_mem n)]
  rw [up]
  calc ∑ p ∈ grid n, N p * p.quote k n j d
      ≤ ∑ p ∈ grid n, (Y p * p.quote k n j d + max (N p - Y p) 0 * (topProfile n).quote k n j d) :=
        sum_le_sum step
    _ = ∑ p ∈ grid n, Y p * p.quote k n j d +
          (∑ p ∈ grid n, max (N p - Y p) 0) * (topProfile n).quote k n j d := by
        rw [sum_add_distrib, sum_mul]
    _ ≤ _ := by nlinarith

/-- Equation (2) of the note, for any `n ≥ 4` and `12 ≤ j < 44`. -/
theorem prefix_fold (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (h4 : 4 ≤ n)
    (Y : Profile → ℚ) (E : ℚ)
    (miss : ∑ p ∈ grid n, max (numerators k n j p - Y p) 0 ≤ 2*E) (d : ℕ) :
    censusRow k hn hj d ≤ Load.unitCap k * foldMoments k n j (inflate Y E n) d :=
  (censusRow_le_numerator k hn hj lo d).trans
    (mul_le_mul_of_nonneg_left (fold_le_inflate k h4 _ Y E miss d) (Load.capPos k))

/-- At `j ≥ 18` the degree scale is one (`scaleLate` at `j+1`), so `quote` is `coeff`. -/
theorem quote_eq_coeff (p : Profile) (k : Fin 3) {n j : ℕ} (lo : 18 ≤ j) (hj : j < 44) (d : ℕ) :
    p.quote k n j d = p.coeff n d := by
  have s := scaleLate k ⟨j+1, by omega⟩ (by simp; omega)
  unfold Profile.quote
  simp only at s
  rw [s, one_pow, mul_one]

/-- Equation (2) on the note's range, with `Vπ(d) = coeff n d` written out (`j ≤ 43` is `hj`; it holds
for every `d`, not only `d ≤ n`). -/
theorem prefix_fold_row (k : Fin 3) {n j : ℕ} (hn : 0 < n) (hj : j < 44)
    (n29 : 29 ≤ n) (n77 : n ≤ 77) (j26 : 26 ≤ j)
    (Y : Profile → ℚ) (E : ℚ)
    (miss : ∑ p ∈ grid n, max (numerators k n j p - Y p) 0 ≤ 2*E) (d : ℕ) :
    censusRow k hn hj d ≤
      Load.unitCap k * ∑ p ∈ grid n, inflate Y E n p * p.coeff n d / 2^256 := by
  have h := prefix_fold k hn hj (by omega) (by omega) Y E miss d
  unfold foldMoments at h
  simpa only [quote_eq_coeff _ k (by omega : 18 ≤ j) hj d] using h

#print axioms censusRow_le_numerator
#print axioms quote_le_top
#print axioms fold_le_inflate
#print axioms prefix_fold
#print axioms quote_eq_coeff
#print axioms prefix_fold_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
