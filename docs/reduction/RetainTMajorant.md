# Tagless four-age step majorant for the natural terminal sum

**Paper specification and numerical evaluation, unrefereed.**
This note states the `Tagless4D` step-maximization majorant on the
`T`-side terminal sum `dutyPrice (Radius.naturalDeck gridUnit)`
under `m1_natural` (`D + T ≤ 1590 µG`), proves why step-maximizing
over the three tag fields `(tx, ty, tz)` while retaining all four
age counts `(k, x, y, z)` is sound against the Lean walk definitions
on `main`, and reports the verified exact-arithmetic comparison on
`q = 6..16` against both the true walk upper bounds `U(q)` and
coarser 1D/2D counter projections.

---

## 1. Context, budget room, and why coarser relaxations fail

In [Uniform2754LightM1.lean](../../src/Uniform2754LightM1.lean)
and [Uniform2754LightNaturalTerminal.lean](../../src/Uniform2754LightNaturalTerminal.lean) 50,
the `T`-side obligation `retain_natural` bounds
`dutyPrice (Radius.naturalDeck gridUnit) ≤ T` over the 28 load
indices `t : Fin 28` (`q = t.val + 1 ∈ {1, …, 28}`). Summing the
true walk upper bounds `U(q)` gives **103.713903664 µG** across
`q = 1..28` (`0` on `q = 1..2`, `0.000016806 µG` on `q = 3..5`,
and `103.713886858 µG` on `q = 6..28`, with `99.16%` of the mass in
`q = 13..28`). Under `m1_natural` (`D + T ≤ 1590 µG` with
`D ≈ 855.12 µG`), there is roughly **631 µG** (**~5.5x–6.0x**
multiplicative room) available for a simpler `T`-side majorant.

Two naive simplifications fail:

1. **Dropping `ChainRimGuide` (`MenuDP` DP policy) inside `naturalDeck gridUnit` is not a valid `T`-only upper bound.**
   In [Uniform2754ChainRimCook.lean](../../src/Uniform2754ChainRimCook.lean) 45–87,
   `MenuDP.cook` (the `T`-side ticket polynomial) and `MenuDP.bake`
   (the `D`-side residual cube) dispatch on the **same** guide query
   `R.quote h k` (`PhysicalSum.ChainRim.guide`). When
   `R.quote h k = .stop` (`action = 0`), `cook` returns the identity
   `x` (paying zero additional `T` tickets) because the remaining
   cube mass is left in `bake` and paid on the `D` side (`Direct guide Y`).
   Replacing `.stop` or `.split` by `.draw` changes the shared
   `Guide` witness `g` and invalidates `Direct g Y ≤ D` unless the
   `D` side is re-proved for the new guide.

2. **Collapsing the non-center ages `(x, y, z)` into 1D `(h, k)` or 2D `(h, k, S)` blows up by `100x–9,300x+`.**
   * **`Counter1D (h, k)`** (`z = q - k`): forgets the untouched
     spare slot count `q - (k + x + y + z)`, promoting every spare
     slot from background arrival rate `num u b` (`1` at `b = 5..7`,
     `16` at `b = 1` for `u = 16`) to age-3 rate
     `unit = den u b / 2048` (`2` at `b = 5..7`, `32` at `b = 1`)
     across all seven blocks (`2,042.5x` at `q = 6`, growing to
     `9,336.6x` at `q = 16`).
   * **`Occ2D (h, k, S)`** (`S = k + x + y + z`): preserves the
     `q - S` spare slots at rate `num u b`, cutting the blowup by an
     order of magnitude, **but still overshoots by `188.6x–535.9x`**
     (and `104.6x–196.1x` even with a 1-bit high-tag refinement
     `Occ2D+1BitTag`) because lumping `(x, y, z)` into `S - k`
     destroys **age-1 / age-2 alias separation**: when `c - s`
     followers leave center at block `b`,
     [Uniform2754SmallDueWindow.lean](../../src/Uniform2754SmallDueWindow.lean) 11–13
     (`Paired.Duty.fullStep`) places them in **age 1 (`x' = c - s`)**,
     which has **zero** arrival rate at block `b + 1`
     (`n = q - k - x`) and **zero early** arrival rate at block
     `b + 2` (`y'' = x'`). Under `(h, k, S)`, all `c - s` slots are
     immediately eligible to act as age-3 (`z`) entrants at block
     `b + 1`.

Keeping all four age counts `(k, x, y, z)` preserves both the exact
spare count `q - k - x - y - z` and exact age-1/age-2/age-3 alias
separation, while erasing only the three tag counters `(tx, ty, tz)`.

---

## 2. State space and canonical maximal-tag lift

Fix load `q ∈ {1, …, 28}`. In Lean, a full walk state is a
7-field `Window`
`w = ⟨k, x, y, z, tx, ty, tz⟩` satisfying
`k + x + y + z ≤ q` ([Uniform2754SmallDueWindow.lean](../../src/Uniform2754SmallDueWindow.lean) 15–27),
paired with the incoming high-bit flag `h : Bool` (and first-stage
flag `fst : Bool`, which is `true` inside recursive `walk` calls and
`false` at the terminal kernel `Later.fast`).

### Definition 2.1 (Four-age counter space and projection)

Define the 4-age counter domain

$$\mathcal{C}_4(q) := \bigl\{(k, x, y, z) \in \mathbb{N}^4 \;\big|\; k + x + y + z \le q\bigr\}, \qquad |\mathcal{C}_4(q)| = \binom{q + 4}{4}$$

(at `q = 28`, $|\mathcal{C}_4(28)| = \binom{32}{4} = 35,960$, so
$|Bool \times \mathcal{C}_4(28)| = 71,920$), with projection

$$\pi(w) := (w.k,\, w.x,\, w.y,\, w.z) \in \mathcal{C}_4(q).$$

### Definition 2.2 (Canonical maximal-tag lift)

Define `maxTag : ℕ → ℕ` and the canonical lift
`ι : 𝒞₄(q) → Window` by

$$\mathrm{maxTag}(a) := \begin{cases} 0 & \text{if } a = 0, \\ 2 & \text{if } a > 0, \end{cases}
\qquad
\iota(k, x, y, z) := \bigl\langle k,\, x,\, y,\, z,\, \mathrm{maxTag}(x),\, \mathrm{maxTag}(y),\, \mathrm{maxTag}(z)\bigr\rangle.$$

Notice two immediate structural properties:

1. $\pi(\iota(c)) = c$, and $\iota(c)$ satisfies
   `fullWithin a (maxTag a)` (`t ≤ 2 ∧ (a = 0 → t = 0)`,
   [Uniform2754SmallDueWindow.lean](../../src/Uniform2754SmallDueWindow.lean) 14) on all three age buckets.
2. In `Paired.Duty.fullStep`
   ([Uniform2754SmallDueWindow.lean](../../src/Uniform2754SmallDueWindow.lean) 11–13),

   ```lean
   def fullStep (w : Window) (q a i hit : ℕ) : Window :=
     let rem := min w.y (q - w.x - a)
     ⟨i, a - i, w.x, rem, hit, w.tx, if rem = 0 then 0 else w.ty⟩
   ```

   the four age counts of the post-step window depend **only** on
   `(w.x, w.y, q, a, i)` — they are completely independent of
   `(w.z, w.tx, w.ty, w.tz, hit)`:

   $$\pi\bigl(\mathrm{fullStep}\;w\;q\;a\;s\;\mathrm{hit}\bigr)
   \;=\;
   \mathrm{step}_4\bigl(q, \pi(w), a, s\bigr)
   \;:=\;
   \bigl(s,\; a - s,\; w.x,\; \min(w.y,\, q - w.x - a)\bigr).$$

   In particular, `w.z` at block `b` ages out to untracked spare at
   block `b + 1`, so the post-transition lookup at block `b` depends
   only on the 3-tuple `(k, x, y)` and `(a, s)` (at most
   $\binom{q + 3}{3} \le \binom{31}{3} = 4,495$ triples `(k, x, y)`).

---

## 3. Transition operator and `Tagless4D` recurrence

Fix cap `C = 5`, grid resolution `R = gridUnit`, width index
`i : Fin 3` (`u = Event.width i ∈ {16, 32, 64}`), load `q`, and
position `d : Fin 4`, matching
[Uniform2754ChainRadiusProofJointShiftLightWalk.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightWalk.lean) 73–95,
[Uniform2754ChainRadiusProofJointShiftLightLoad.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightLoad.lean) 55–98,
and [Uniform2754ChainRadiusProofJointShiftLightTotal.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 59–98.

### Definition 3.1 (Tag-saturated one-step cost and walk)

Define `walk4D` recursively for `m = 0, …, 7` (`b = 7 - m`) on
any counter tuple `c = (k, x, y, z) ∈ 𝒞₄(q)` by:

1. **Terminal base (`m = 0`, `b = 7`):**

   $$W_7(h, \mathrm{fst}, c) := \mathrm{Later.fast}\; 5\; R\; i\; q\; d\; h\; \mathrm{fst}\; (\iota(c))$$

   ([Uniform2754ChainRadiusProofJointShiftLightTotal.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 59–61).

2. **Backward walk step (`m + 1` steps remaining, `b = 7 - (m + 1) ∈ {0, …, 6}`):**

   $$W_b(h, c) := \sum_{n=0}^{q} \mathrm{Reuse.vectorCost}\; 5\; u\; b\; q\; (\iota(c))\; h\; \mathrm{true}\;
   \bigl(\mathrm{incomingWord}\; u\; b\; q\; (\iota(c))\bigr)\; \widetilde{W}_{b+1}\; n,$$

   where $\widetilde{W}_{b+1}(h', \_, w') := W_{b+1}(h', \pi(w'))$
   (with $W_7(h', c') := W_7(h', \mathrm{false}, c')$ at $b + 1 = 7$).
   Unfolding `Reuse.vectorCost`
   ([Uniform2754ChainRadiusProofJointShiftLightVector.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightVector.lean) 186–193),
   note that `billVector 5 u b q (ι(c)) h true M n h' t 1363` reads
   `ι(c)` **only** through `w.k` (since rank transition counts depend
   only on `(u, b, w.k, e, l, h, fst, h', t)`), and for each
   `s ∈ range (k + n + 1)`, `h' : Bool`, `t : Fin 4`:

   $$\widetilde{W}_{b+1}\bigl(h',\, \mathrm{true},\, \mathrm{fullStep}\;(\iota(c))\;q\;(k+n)\;s\;(\text{if } s = k+n \text{ then } 0 \text{ else } t.\mathrm{val})\bigr)
   = W_{b+1}\bigl(h',\, \mathrm{step}_4(q, c, k+n, s)\bigr).$$

   Thus the `∑ t : Fin 4` inner sum collapses immediately to the
   tag-summed rank multiplicity
   $\bar{M}(u, b, k, e, l, h, \mathrm{fst}, h', s) := \sum_{t : \mathrm{Fin}\;4} \mathrm{mult}(t)$
   times $W_{b+1}(h', s, k + e + l - s, x, \min(y, q - x - k - e - l))$.

3. **Stage totals (`p = 0, …, 7`):**
   Replacing `Later.fast` and `Later.walk` in `Later.ticket`
   ([Uniform2754ChainRadiusProofJointShiftLightLoad.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightLoad.lean) 67–76) by $W_7$ and $W_{b+1}$:
   * `p = 0` (`b = 7`): sum prescribed stage-6 mass `V(s)` against
     $W_7(\mathrm{false}, \mathrm{false}, \pi(\mathrm{start}\;s))$.
   * `p = 1..6` (`b = 7 - p ∈ {1, …, 6}`): sum over
     `y ∈ (allMarked q).image young` and `n ∈ range (q + 1)` of
     `Reuse.vectorCost 5 u b q (Paired.Duty.start y) false false (incoming q u b 14 y (V y))`
     evaluated against continuation $\widetilde{W}_{b+1}$.
   * `p = 7` (`b = 0`, root): `0` (block `0` has zero entrants and zero payable root demand).

---

## 4. Why step-maximizing over `(tx, ty, tz)` is sound

All coefficients in `Later.fast`, `Reuse.vectorCost`, `Later.walk`,
`Later.completeStage`, and `incoming` are in `ℕ` (nonnegative), and
`Later.nextBound` / `Later.walkBound`
([Uniform2754ChainRadiusProofJointShiftLightTotal.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 68–86)
already establish monotonicity of `vectorCost` and `walk` with
respect to their continuation kernel `F ≤ G`.

To prove that $W_b(h, \pi(w))$ upper-bounds the true walk
`Later.walk 5 u q (fun h _ w => Later.fast 5 R i q d h false w) (7 - b) h true w`
for every reachable window $w$ (including windows emitted by
`fullStep` where `tx ∈ {0, 1, 2, 3}` ranges over all of `Fin 4`),
it suffices to check **two pointwise `ℕ`-inequalities** under the
invariant

$$\mathrm{ValidTags}(w) \;:=\; (w.x = 0 \to w.tx = 0) \;\wedge\; (w.y = 0 \to w.ty = 0) \;\wedge\; (w.z = 0 \to w.tz = 0) \;\wedge\; w.tx < 4 \;\wedge\; w.ty < 4 \;\wedge\; w.tz < 4.$$

`Paired.Duty.start s` has tags in `{0, 1}` obeying `a = 0 → t = 0`,
and `fullStep w q a s (if s = a then 0 else t.val)` for `t : Fin 4`
preserves `ValidTags` because `x' = a - s = 0 ↔ s = a` forces
`hit = 0`, and `z' = rem = 0` forces `tz' = 0`
([Uniform2754SmallDueWindow.lean](../../src/Uniform2754SmallDueWindow.lean) 11–13,
[Uniform2754ChainRadiusProofJointShiftLightVector.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightVector.lean) 191).

### Lemma 4.1 (Incoming polynomial monotonicity for all `ty, tz ∈ {0, 1, 2, 3}`)

For every `w` satisfying `ValidTags(w)` and `k + x + y + z ≤ q`,
every `u ∈ {16, 32, 64}`, `b ∈ {1, …, 7}`, and every packed degree
index `r = e + (q + 1) * l`:

$$\mathrm{incomingWord}\; u\; b\; q\; w\; r \;\le\; \mathrm{incomingWord}\; u\; b\; q\; (\iota(\pi(w)))\; r,$$

and similarly `rowWeight q u w r ≤ rowWeight q u (ι(π(w))) r` at `b = 7`.

**Proof.** By [Uniform2754ChainRadiusProofJointShiftAge.lean](../../src/Uniform2754ChainRadiusProofJointShiftAge.lean) 46–48,
`incomingWord u b q w r` unpacks the $(E^e L^l)$ coefficient of
`Paired.Duty.RefinedGate.integerBlock w u b q E L`
([Uniform2754ChainRadiusProofPalette.lean](../../src/Uniform2754ChainRadiusProofPalette.lean) 89–92):

```lean
def trim (w : Window) (a c : ℕ) :=
  if (a = 2 ∧ w.ty = 3 ∨ a = 3 ∧ w.tz = 3) ∧ c = 2 then 1 else c

def integerBlock (w : Window) (u b q E L : ℕ) :=
  let part := fun a t => 1 + rateUnit u b false a t * E + rateUnit u b true a t * L
  let extra := 1 + num u b * E + num u b * L
  blockProduct (erased w) q 1 1 (fun c => part 2 (trim w 2 c)) (fun c => part 3 (trim w 3 c)) extra
```

Fix age `a ∈ {2, 3}` with count `m = w.y` (or `w.z`) and tag
`t = w.ty` (or `w.tz`).
* If `m = 0`, `ValidTags(w)` gives `t = 0 = maxTag(0)`, so the factor is `1` on both sides.
* If `m ≥ 1`, `maxTag(m) = 2`. Under `erased` and `trim`, the badge multiset of size `m` assigned to the `m` slots of age `a` for each `t ∈ {0, 1, 2, 3}` is:
  * `t = 0`: `(1, 1, 1, …, 1)`
  * `t = 1`: `(2, 1, 1, …, 1)`
  * `t = 3`: `(4, 1, 1, …, 1)` (`erased` maps `3 ↦ 2` giving `(4, 2, 1, …)`, and `trim` replaces `c = 2` by `1`)
  * `t = 2`: `(4, 2, 1, …, 1)` (or `(4)` when `m = 1`).

  In **every** slot `j ∈ {0, …, m - 1}`, the badge under `t = 2` is
  $\ge$ the badge under any `t ∈ {0, 1, 2, 3}` (`4 ≥ 4, 2, 1` at
  `j = 0`, and `2 ≥ 1` at `j = 1`). By `monoEnter`
  ([Alias29ContactsPairGate.lean](../../src/Alias29ContactsPairGate.lean) 21–22),
  `rateUnit u b d a c` is nondecreasing in `c ∈ {1, 2, 4}` for both
  `d = false` (`E`) and `d = true` (`L`). Because all coefficients
  are in `ℕ`, multiplying linear factors `1 + α_j E + β_j L` with
  larger nonnegative coefficients yields a coefficient-wise larger
  polynomial in `(E, L)`. *(The `Walk`/`HighWalk` scripts evaluate
  `Alias29ContactsPairUnit.integerBlock`, which assigns
  `(2, 2, 2, 1, …)` at `t = 3` and boosts spare slots from `num u b`
  to `den u b / 2048` when `z = 4` or `y = 4 ∧ d = true`; direct
  polynomial expansion likewise satisfies
  `(1 + 4uX)(1 + 2uX)(1 + uX) = 1 + 7uX + 14u²X² + 8u³X³ ≥ (1 + 2uX)³ = 1 + 6uX + 12u²X² + 8u³X³`
  coefficient-wise, and `num u b ≤ den u b / 2048` by `smallStart` at
  [Alias29ContactsPairGate.lean](../../src/Alias29ContactsPairGate.lean) 24, so both variants dominate `RefinedGate.integerBlock`.)* ∎

### Lemma 4.2 (Terminal fee monotonicity at `b = 7` for all `tx, ty, tz ∈ {0, 1, 2, 3}`)

For every `w` satisfying `ValidTags(w)` and `E, L ∈ ℕ`:

$$\mathrm{WideFinal.contracted}\; 5\; R\; i\; q\; d\; h\; \mathrm{fst}\; w\; E\; L
\;\le\;
\mathrm{WideFinal.contracted}\; 5\; R\; i\; q\; d\; h\; \mathrm{fst}\; (\iota(\pi(w)))\; E\; L,$$

and hence (combining with Lemma 4.1 on `rowWeight`)
`Later.fast 5 R i q d h fst w ≤ Later.fast 5 R i q d h fst (ι(π(w)))`.

**Proof.** In `WideFinal.contracted` and `WideFinal.cached`
([Uniform2754ChainRadiusProofJointShiftLightContract.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightContract.lean) 59–69),
`z = advance w E L = { w with k := w.k + E + L }` preserves
`(x, y, z, tx, ty, tz)`, and both `weight` and `chosenFees` read `z`
only through `(z.k, w.x)`. The tags `(tx, ty, tz)` enter solely via
`WideFinal.splitLanes`
([Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightSplitMenu.lean) 71–88)
in the three `Finset.sup` quantities `coldRows`, `hotRows`, and
`quietRows`, taken over `choices n d z 0 0 away` and
`choices n d z 0 0 near` (filtered by `billFlag` / `legalFlag`,
[Uniform2754ChainRadiusProofJointShiftSurface.lean](../../src/Uniform2754ChainRadiusProofJointShiftSurface.lean) 29–31):
* `upperProfile n d z 0 0 f` depends only on `(z.k, z.x, z.y, z.z)`
  and the 6-bit flag vector `f`, not on `(z.tx, z.ty, z.tz)`.
* For each age bucket with count `m > 0` and pair of flag bits
  `(a_low, a_high) ∈ {0, 1}²`, `legalFlag` permits `{(0, 0)}` at
  `t = 0`, `{(0, 0), (1, 0)}` at `t = 1`, `{(0, 0), (0, 1)}` at
  `t = 3`, and `{(0, 0), (0, 1), (1, 0), (1, 1)}` at `t = 2`
  (intersected with `a_low + a_high ≤ m`). Thus for every
  `t ∈ {0, 1, 2, 3}`, the admissible flag pairs at `t` are a subset
  of those at `t = 2 = maxTag(m)` (and equal at `m = 0, t = 0`).
  Hence `choices n d z 0 0 pick ⊆ choices n d (ι(π(z))) 0 0 pick`
  for both `pick = away` and `pick = near`, and `Finset.sup_mono`
  yields the claim. ∎

### Theorem 4.3 (Soundness of `Tagless4D`)

For every `m ∈ {0, …, 7}` (`b = 7 - m`) and every `w` satisfying
`ValidTags(w)` and `w.k + w.x + w.y + w.z ≤ q`:

$$\mathrm{Later.walk}\; 5\; u\; q\; (\lambda h\; \_\; w' \Rightarrow \mathrm{Later.fast}\; 5\; R\; i\; q\; d\; h\; \mathrm{false}\; w')\; m\; h\; \mathrm{true}\; w
\;\le\; W_{7-m}(h, \pi(w)),$$

and consequently every per-stage and per-load `Tagless4D` sum is an
upper bound on the corresponding `Later.stage` / `dutyPrice (Radius.naturalDeck gridUnit)` load term.

**Proof.** Induction on `m`:
* `m = 0`: Lemma 4.2 (`fst = false`).
* `m ↦ m + 1` (`b = 7 - (m + 1)`): Bound the continuation inside
  `Reuse.vectorCost` via `Later.nextBound`
  ([Uniform2754ChainRadiusProofJointShiftLightTotal.lean](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) 68–76)
  and the induction hypothesis at `fullStep w q (w.k + n) s hit`
  (which satisfies `ValidTags` and `k' + x' + y' + z' ≤ q`). Once the
  continuation is $\widetilde{W}_{b+1}(h', \_, w') = W_{b+1}(h', \pi(w'))$,
  neither `billVector` (which reads only `w.k`) nor
  $\pi(\mathrm{fullStep}\;w\;q\;(w.k + n)\;s\;\mathrm{hit}) = \mathrm{step}_4(q, \pi(w), w.k + n, s)$
  depends on `(w.tx, w.ty, w.tz)`. Since `vectorCost` is a
  nonnegative `ℕ`-linear combination of `incomingWord u b q w r`,
  replacing `w` by `ι(π(w))` increases each term by Lemma 4.1,
  yielding $W_b(h, \pi(w))$. The stage-entry step (`p = 1..6`) holds
  by one final application of `Later.nextBound` on `completeStage`. ∎

---

## 5. Verified exact-arithmetic ratios across `q = 6..16`

All values below are in billionths of a micro-unit (`10^-9 µG`,
upward-rounded per `(u, b)` stage as in `Walk.py` / `HighWalk.py`):

| `q` | True `U(q)` (`10^-9 µG`) | `Tagless4D` (`10^-9 µG`) | `Tagless4D / U` | `Occ2D+1BitTag / U` | `Occ2D / U` | `Counter1D / U` |
|---:|---:|---:|---:|---:|---:|---:|
| `6` | `191,612` | `3,907,831` | `20.395x` | `196.11x` | `535.94x` | `2,042.5x` |
| `7` | `1,393,237` | `22,862,962` | `16.410x` | `182.08x` | `462.50x` | `1,924.3x` |
| `8` | `7,129,420` | `99,044,964` | `13.892x` | `166.27x` | `397.53x` | `1,961.5x` |
| `9` | `27,877,496` | `339,498,103` | `12.178x` | `150.58x` | `341.21x` | `2,112.0x` |
| `10` | `86,392,893` | `947,504,246` | `10.967x` | `139.84x` | `302.13x` | `2,458.7x` |
| `11` | `225,875,004` | `2,282,258,807` | `10.104x` | `131.25x` | `271.59x` | `2,983.2x` |
| `12` | `521,530,478` | `4,945,717,405` | `9.483x` | `124.92x` | `248.57x` | `3,672.6x` |
| `13` | `1,032,007,513` | `9,361,524,374` | `9.071x` | `121.41x` | `233.05x` | `4,673.9x` |
| `14` | `1,864,617,807` | `16,383,276,942` | `8.786x` | `115.86x` | `215.29x` | `5,782.8x` |
| `15` | `2,907,203,637` | `23,776,860,121` | `8.179x` | `104.64x` | `188.64x` | `6,665.6x` |
| `16` | `4,068,559,773` | `32,266,594,255` | `7.931x` | — | — | `9,336.6x` |

### Observations for the `m1_natural` proof design

1. **Monotonic improvement with `q` across `q = 6..16`:**
   `Tagless4D / U(q)` drops monotonically from `20.395x` at `q = 6`
   to `9.483x` at `q = 12` and **`7.931x`** at `q = 16` (summing to
   `90.429050 µG` vs `10.742779 µG` true across `q = 6..16`, i.e.
   `8.418x` cumulative through `q = 16`), because the at-most-two
   tagged slots `(4, 2)` inside an age bucket of size `m` become a
   smaller fraction of the `m` slots as `q` grows.
2. **Comparison to the `~5.5x–6.0x` (`~631 µG`) `m1_natural` room:**
   `Tagless4D` alone (`~7x–8x` in the dominant `q ≥ 15` band) is
   within roughly `1.3x–1.5x` of the full `m1_natural` room without
   keeping any tag bits, whereas dropping any of the four age counts
   (`Occ2D` or `Counter1D`) loses `> 100x`. Retaining **one bit** of
   tag information on the hot age-1 bucket (`tx = 0` vs `tx > 0`, or
   separating `tx ∈ {0, 1}` from `tx = 2`) is the minimal further
   refinement if the `q = 17..28` tail (currently being evaluated in
   extended fixed point without `2^-500` rank-rate clamping) stays
   slightly above `6.0x`.
