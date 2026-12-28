# Smaller direct rectangles at 2,752

These changes to [Warm series](WarmSeries2752.md) are exact before
any upward rounding. They cut the rectangular fee volume from
3141986910 to 944631630 digit slots.

## Pull the count-independent lanes outside k

Use [AnyShare.earlyZero](../../src/Uniform2754ChainWarmProofTraceLagHornerAnyShare.lean).
In the low region all odd m use owner zero. Their six distinct
first keys are 1,3,5,7,9,15. The three triples containing zero
have key 7. All candidates in a given such supremum have owner
zero. The count may always be replaced by zero, even at s+p>12.
The remaining seven low first keys are even and keep count k.
No additional low lanes for countKey are needed.

For q≥13 in the high region the cardinality-four key has a unique
mask 15. Its owner is zero. In MenuFirst.combinedPrice the only
dependence on count is through k(2^(d+1)−2), zero at d=0.
The start argument is independent of count. This proves the
analogue of leftZero also for the high flag in this case. Keep
the other three high cardinalities separate at each k.

For each of the shared keys fix q,s,p and take s≤k≤q−p.
The whole fee is now independent of k once the rear key is
given. In particular the early degree a≤p is available for
each such k. Sum the dual inputs over k **after** assigning
the actual mask, bucket and schedule and enforcing all guards.
Only then round and multiply against the common fee. This
costs some additions and only one dot for the shared keys.
Keep k-dependent lanes in the fixed-k modules. Add a shared
part per q, or batch those parts into the existing modules.
For the consumer in AnySmall.loadVia choose values d equal
to the original total at d. The four upper obligations are
then reflexive. For bill, reorder the aggregate sum by the
keys above and apply the new joint upper bound once under
entryRate, which is nonnegative by WidthBasis.nn.

## Trim the t products

Write n=q−k, t=e−s and d=a−r. Use the slot formula of Warm
series with y varying fastest and the s lane outermost.
In a product for t allow only d+t≤n. When the p origin is
shifted, the origin for the two factors must add to it.
No packing operation crosses a field boundary.

* Low: split s at four as before. In an interval [l,h] cap
  h also at 12. Use P=min(n,24−l), p=0…P and y stride
  min(24,P+h)+1. The product for t ends at s=min(h,12−t),
  so store s in increasing order. Trim d to P−t. Use 30 rear
  lanes below four or at q=12 and ten otherwise.
* High rear e>12: use t₀=max(0,13−k), p=t₀…n and stride
  q+1. Pack d in front and t−t₀ in back. Take s descending
  from k to max(0,13−n). For this t stop at max(0,13−t).
* High front a>12 with e≤12: require n≥13. Use p=13…n
  and stride q+1. Since t≤12, the least d is 13−t. Pack
  d−(13−t) in front and zero in back. Advance the unshifted
  triangle by the original recurrence. Use increasing s from
  zero through min(k,12−t). Both high rectangles use ten
  rear lanes.
* For shared lanes take a separate product family at each s.
  The low p ceiling is min(q,24)−s and t≤12−s. High rear
  has p,t from max(0,13−s) through q−s. High front has
  13≤p≤q−s and 0≤t≤12−s. Apply the same origin shifts.

Shortening a product uses only an outer s prefix. When adding
products, keep the full accumulator stride and zero-extend the
shorter words. The counts below price the products. They do
not price that addition or the masked-out zero coefficients.

## Work check

Run `python3 -I -B docs/reduction/scripts/warm_lanes_2752.py`.
The [enumeration](scripts/warm_lanes_2752.py) checks the key
partition and extreme p,y indices over all structural degrees.

| Product class | Digit slots |
|---|---:|
| Low by k | 718258590 |
| High rear by k | 116568510 |
| High front by k | 30005430 |
| Low shared | 71178660 |
| High shared | 8620440 |

This gives 14879 products and 104496100 output slots for
the reversed dots. With the same 640-bit radix and GMP rates
as in the rounding estimate the multiplication-only proxy is
0.505 CPU hours. Against the WarmBatch2752 calibration of
879f715885 these volumes are 360.35 fee batches and 398.63
dot batches. Use 399 times the calibration user seconds plus
a separate import allowance as a linear sensitivity estimate.
Widths, sparsity and operand ratios vary. The four-hour
target must also cover price assembly, menu generation,
proofs and the remaining direct loads.
