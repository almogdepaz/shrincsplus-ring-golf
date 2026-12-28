# Scaling the selected warm component

Use the [count and sensitivity check](scripts/warm_scale_2752.py).
EightMenu.owned partitions the fifteen positive masks by their
lowest set bit into groups of 8, 4, 2 and 1. AnySmall.subtotal
already sums all sixteen last masks. For one load q, the k loop
therefore gives 15(q+1) cash terms and the s loop gives
15(q+1)(q+2)/2 components of the [selected shape](WarmRowBridge2752.md).
These are structural counts before any vanishing terms are removed.

| Loads | Cash terms | Components |
|---|---:|---:|
| 28 | 435 | 6525 |
| 12–28 | 5355 | 61965 |
| 9–28 | 5850 | 64950 |
| 3–28 | 6435 | 67275 |

Use the shared high-load plan only for 12–28. The last two
lines count the loops if used there. The small-load proofs have
their own representations. In particular s=4 is just one of
fourteen values at k=13, and below the cap the two schedule
branches must be retained.

## Compact proposal for the 61965 high-load components

Target 1500956 additional Lean source bytes, 2.68 thread-hours
and 10.94 GB peak before overhead under the assumptions below.
The 2 MB goal leaves 499044 bytes for overruns and other warm
files. Existing shared dependencies are counted once in the
whole tree. These figures are a design budget. In particular
the 50 microsecond residual cost is unmeasured.

1. Read the main Cube16B8.data once per (j,b,h) in the
   [dual calculation](WarmShared2752.md). Immediately reduce
   the amount columns to the seven channels. Form the late sums
   and debt maxima in the order of the [bridge](WarmRowBridge2752.md).
   Reuse the n+j≤28 grid. Use main’s Cube16B7 for the two left
   bills and preserve the schedule envelope through its last rise.
2. Build the [menu bank](WarmMenuShare2752.md) by load from
   the main policy inputs, sharing residuals within a pass.
   Form the early suffix and rear products once per distinct key.
   Keep the front and dual series in Lean as functions of a
   slice. Pass packed words directly to a batch, without printing
   any input, intermediate fee or weight table.
3. Group by k and share the count-independent lanes in module q.
   Use one checked scalar per batch and prove the reduction to
   loadVia generically. A closed definition referenced by several
   different proofs need not be cached by the kernel. Measure
   repeated evaluation with separately closed checks, and
   combine reductions that would otherwise regenerate the bank.

## Source

The selected development on bramcohen/w9-warm-masks adds 7582186 Lean bytes.
Repeating that payload on the high loads would cost 437.56 GiB.
Even repeating only the measured 104.31 user seconds for the
final WarmAll calculation gives 1795 user hours at constant
cost per component. These are replication scenarios, not
predictions across varying q.

The consumer and raw-input proof alone need 6770586 new Lean
bytes after omitting the synthetic lane modules and the separate
front and rear probes. Using Cube16B8.data directly would remove
the ten quote modules (2820302 bytes) and the local mask book
(80021 bytes). Each of the 160 relevant sheet entries in the
main sources at c1e19cca uses the proposal at width 16, band 8,
degree j+b and second count b. Reading that cube directly also
eliminates the need for a quote-to-cube inequality. The cube's
own cost remains in the full import closure.

For a size experiment, replace every nonzero literal x by the
shorter of its hexadecimal spelling and an odd literal shifted
left by its trailing zero count. Use explicit nonzero cells,
defaulting to zero. Before this step divide each weight by
the greatest common divisor across its channel, multiplying it
back on lookup. The four resulting files occupy 38373 bytes
for WarmAll, 426952 for WarmWeights, 423351 for WarmAllFee and
322523 for WarmPool. That leaves 1765934 new Lean bytes in this
experiment. It is a source measurement only. Many more pattern
matches may increase compilation cost.

For production keep the [lane schedule](WarmModules2752.md) and
generate each input by a shared definition. Literal dual fields
at 176 bits each cost 4597828400 hexadecimal characters, even
before front and rear data. Instead keep one bound per batch.
For a positive subtotal z take d=max(0,bitlength(z)−80) and
u=ceil(z/2^d). Check z≤u·2^d directly. The excess is zero for
d=0 and otherwise less than z·2^−79. Use zero for z=0. Check
the sum against the actual allowance after both this rounding
and [block rounding](WarmRound2752.md). Reserving 36 bytes
for each bound expression in place of the 614 synthetic
literals gives 452380 bytes including the common kernel.
This leaves the real generators and proof bridges to add.
For example a 1 MiB allowance for those gives a 1.50 MB
increment including the schedule. That allowance is a design
target, not a measurement of those missing files or of the
entire submitted tree.

## Time and memory sensitivity for 12–28

Start with the measured 0.358 thread-hours for synthetic
[packing and dots](WarmTiming2752.md). Charge one rear pool
per load at the pilot's 157.32 CPU seconds and one pass over
the 1506960 amount positions at 104.31 user seconds per 337280
pilot positions. This gives a proxy of 1.230 hours. The pilot
pool covers only s=4, while the payment timing includes work
beyond extracting amounts. Neither extrapolation bounds real
cost. The sharing assumption requires retaining results across
uses, including across kernel reductions.

Amortize **all** additional work over 104496100 output slots,
including construction of the [menu bank](WarmMenuShare2752.md),
the rest of the rear work, [shared dual](WarmShared2752.md),
below-cap envelope, transfers, repeated reductions and proofs.

| Additional microseconds per slot | Total thread-hours |
|---:|---:|
| 25 | 1.96 |
| 50 | 2.68 |
| 60 | 2.97 |
| 100 | 4.13 |
| 200 | 7.04 |
| 500 | 15.74 |

The three thread-hour warm target allows 60.96 additional
microseconds per slot. A 50 microsecond working estimate leaves
about 19 minutes of headroom. The four thread-hour sensitivity
would allow 95.4 additional microseconds per slot. Even ten thread-hours allow only 302.1. Measure a
real below-cap batch and a high-degree batch with every input
generated before relying on either figure. Wall time depends
on scheduling and the other builds.

One serial lane peaked at 3.85 GB with synthetic inputs. The
rear probe peaked at 7.09 GB. If one of each working set stays
live together, provision 10.94 GB before additional imports,
front and dual state. Two such concurrent processes would use
21.88 GB before overhead. Neither isolated run bounds retention
in the combined run. Separate large producers and consumers
and measure the resident set before scheduling concurrency.
The current evidence does not certify the 24 GiB gate.

## Proof split

* The menu proof connects the raised front and pooled rear
  choices to shared and proves the digit and composition bounds.
* The book and moment proof uses Cube16B8.data directly, identifies
  the hot inputs and payouts and checks the first-book left bills.
* The arithmetic proof formalizes the [row exchange](WarmRowBridge2752.md),
  [coefficient calculation](WarmSeries2752.md), carry bounds,
  rounding and the exact grouping of shared lanes.
* The schedule proof supplies the below-cap rise and anchor
  identities, preserving their maximum and subtraction order.
* The ledger proof combines the four owners under the nonnegative
  entry rate, checks each load allowance and applies loadVia.
  It also needs the separate small-load witnesses.

The fixed-component theorem proves none of these generic
identifications by itself.
