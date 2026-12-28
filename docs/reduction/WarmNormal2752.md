# Normalizing rear menu words at 2,752

Use the [merged pass order](WarmProduction2752.md) and round
upward **inside** the single-slot recurrence. A raw rear digit
at full degree 28 uses 1488 bits. The proposed normalized digit
uses 320 bits including the room for intermediate products.
This note covers the single-slot bank only.

## Sparse timing

At load 12, rear slot 8, cap 479, store the maximum live
allowance at each (level, residual). Evaluate a level in
increasing residual order and process the lowest fee level
first. A single-action child occurs earlier within that level.
A repeated-action child belongs to the already computed next
level. Since a push raises degree by one, each child is needed
only through the parent allowance minus the number of pushes.
Thus one lookup followed by truncation suffices for every
smaller request. The sparse plan records positive residuals
and degrees only. A missing nonterminal must have no path to
the unit at the requested allowance.

On bramcohen/w9-warm-live at 8b269f0fd1, WarmReuse2752.lean
and WarmReuseFull2752.lean forced the **unrounded** packed
outputs by remainder in a serial kernel run. Both checks
passed with zero private imports and no axioms. The Python
comparison checked the full words. A remainder alone does
not certify equality.

| Degree | States | Retained edges | Bit positions | User s | Peak GB |
|---|---:|---:|---:|---:|---:|
| 8 | 39 | 91 | 18543168 | 0.58 | 0.80 |
| 12 | 77 | 241 | 232544000 | 0.78 | 1.18 |

Apply the [same calibration](WarmProduction2752.md) to
827888188508 positions after subtracting 0.46 user seconds
for imports. The degree 8 sample gives 1.488 user hours for
the menus, the degree 12 sample 0.316. Including the synthetic
dots and quote proxy gives 1.976 and 0.804 respectively.
That leaves 35.3 or 75.7 microseconds per output position
within three hours for all omitted costs. Multiplying the peak
above 0.75 GB by the ratio of the largest pass to each sample
gives stress cases of 81 and 56 GB. Neither sample establishes
that the largest pass fits.

## Scaling rule

For the raw coefficient X at (degree n, marked count s, index h)
keep an integer upper bound on

    X · 2^(80 + 8h − 2s − 42n).

The unit becomes 2^80. On the four push coefficients, first
apply the ordinary or fresh maxima as before. Multiply the h
coefficient by 256, divide the marked coefficient by 4 and
multiply the mixed coefficient by 64. All these operations are
exact for the tested fields. Call this transformed push F.
The remaining factor for a push is 2^−42. For a single action
sum the transformed pushes times their original rounded integer
weights and divide upward by 2^42 once.

For a repeated action put

    w_j = ceil(2^(32j)/j!)
    e_j = 32j − floor(log₂(j!))
    c_j = ceil(w_j · 2^(68−e_j)).

The exact Horner stage H_j adds the child times w_j to one push
of H_(j+1). Maintain the same upper invariant for H_j with an
extra factor 2^(−e_j). Given the scaled child Y and the scaled
next stage Z, compute

    ceil((c_j · Y + 2^(68−42+e_(j+1)−e_j) · F(Z))/2^68).

The shift is nonnegative through degree 28. Multiplying by
2^−68 makes the child multiplier at least w_j · 2^(−e_j).
The next-stage multiplier is exactly the change of scale under
one push. All four push coefficients are nonnegative, with the
fresh rule acting only at the constant digit. Backwards induction
from the zero tail proves the invariant. At j=0 the extra
exponent vanishes. This also proves preservation of zeros and
positive support since every positive term rounds upward and
zero rounds to zero.

## Carry check and comparisons

At each degree propagate a single bound on the largest digit.
For a push multiply the previous bound by the sum of the four
transformed ordinary coefficients. The ordinary coefficients
dominate the fresh ones. For sums, weights, shifts and ceilings
use the same nonnegative operations on the bounds. Clip the
bound vector to the same degree as the child before each push.
The test includes the added bias 2^l−1 before division by 2^l.
When every resulting bound fits, the packed addition carries
nowhere. After shifting the whole word right by l, retain the
low 320−l bits of each digit to exclude the next digit's spill.

Run `python3 -I -B docs/reduction/scripts/warm_normal_2752.py`.
The [script](scripts/warm_normal_2752.py) checks 111 rear
passes, finding a maximum of **312 bits**, and compares the
load 12 slot 8 output with exact evaluation. Pass `--all`
to compare every root of each pass with the unrounded calculation.
For the four high fresh passes at load 28 the check finds
145501 positive digits across 18 roots. Zeros agree and every
positive result is above or equal to its exact value with
relative excess at most 2^−67. This comparison uses integer
cross products before restoring the scale.

The normalized scale can be removed by multiplying a digit by
2^(42n+2s) and dividing upward by 2^(80+8h). This final ceiling
can incur an extra unit and was excluded from the relative
comparison. Subsequent composition, the cash inequality and
actual kernel memory for normalized words remain open.
