# Production budget for the high-load menus

Use the main books with the [shared lanes](WarmModules2752.md).
This updates the menu proxy in [the resource model](WarmScale2752.md)
for all 61965 components of q=12,…,28. The plan requires one
evaluation of each retained menu state. The current timing code
does not establish that sharing or the 8 GB module limit.

## Live checks

The probe sources in this section are on bramcohen/w9-warm-live.
They are outside the production source budget. The isolated runs
were serial and used no private imports. User times include imports.

| Source | Calculation | User s | Peak GB |
|---|---|---:|---:|
| Cube16B7 and Cube16B8 imports | Baseline | 0.46 | 0.75 |
| WarmLive2752.lean | 25 positions, both prices | 25.36 | 6.59 |
| WarmLiveDual2752.lean | Prices with unit fees | 0.56 | 0.79 |
| WarmLiveMenu2752.lean | Fees with unit prices | 24.59 | 6.54 |
| WarmLivePrune2752.lean | Same fees after pruning | 1.09 | 0.94 |
| WarmBulk2752.lean | One rear word through degree 8 | 0.62 | 0.81 |
| WarmBulkFull2752.lean | One rear word through degree 12 | 2.38 | 2.62 |

At q=12, k=8 and m=v=1, the 25 positions take s,p=0,…,4,
y=0 and channel 6. They use both left-bill coefficients at
occupancy index 8 and the actual books. They omit the general
moment transforms and the below-cap slope. The last two rows
force a whole packed word by checking a remainder. Their
independent Python checks compare the entire word. A timing
remainder cannot serve as a certificate of equality.

## Evaluation order

1. Use the [single-slot bank](WarmMenuShare2752.md), 203 front
   passes and 111 rear passes. For a fixed policy, store one
   feasibility bit at 2(r−1) per positive residual r. A bit
   means that the unit terminal is reachable in at most d
   pushes. Stops always succeed. Single actions shift the
   preceding degree mask by each permitted fee level, filling
   nonpositive residuals with ones. For repeated actions take
   the next level at d or shift this same repeated-action mask
   for d−1 by the current fee level. At d=0 only the next level
   contributes to the latter rule. Select by the policy bits.
2. Propagate demand in the other direction as in the
   [residual count](WarmPruneCounts2752.md). Compute each
   requested state only at its greatest live allowance.
   Store results in topological order by increasing level and
   increasing residual within a level. Discard each value after
   its final consumer. The count assumes a shared lookup,
   including across different k using the same pass.
3. Within a pass let D be the greatest requested degree. Pack
   the rear at digit n(D+1)²+s(D+1)+h and the front at
   n(D+1)+h. Use 53D+4 or 51D+4 bits by the
   [menu bound](WarmMenuBound2752.md). Truncate the outer n
   dimension at the local degree. Keep inner strides fixed.
   The fresh correction applies only to the constant term.
4. Group production reductions by load and common menu
   dependencies. Feed completed words directly to the
   [lane products](WarmLanes2752.md). Retain only scalar
   ceilings. Keeping a definition in an imported module
   does not guarantee reuse by separate kernel checks.
   A split that recomputes a pass has to pay for it again.

## CPU sensitivity

Run `python3 -I -B docs/reduction/scripts/warm_production_2752.py`.
The [check](scripts/warm_production_2752.py) counts one parent
rectangle per retained child. At local degree d in a rear
pass this is (d+1)(D+1)²(53D+4) bits. Omit one inner dimension
in front and use the front width. The aggregate is 108610766042
front bits and 719277422466 rear bits. The two rear probes use
the actual widths 448 and 640. Apply the same per-bit price
to both sides as a sensitivity estimate.

| Calibration | Marginal user s | Bit positions | Bank user h | Including dots and amounts |
|---|---:|---:|---:|---:|
| D=8 | 0.16 | 18906048 | 1.946 | 2.434 |
| D=12 | 1.92 | 268885760 | 1.642 | 2.130 |

Subtract 0.46 seconds as an import proxy. Add 0.358 thread-hours
for the synthetic dots and 0.12946 user hours for the amount
proxy. These are partial costs. Under three thread-hours the
remaining allowance is only 19.5–30.0 microseconds per output
position for system time, general dual work, menu composition,
the schedule envelope, imports, repetition and other proofs.
By contrast, simply scaling 1.09 user seconds by the ratio
268030/121 of retained child counts gives 0.671 user hours.
That model ignores the increased operand lengths.

## Memory and source risks

The largest pass is q=28, slot 10, high, fresh. It has 203
merged nonterminal states, 858 retained children and 29854840656
bit positions, 111 times the D=12 probe. The state payload sum
alone is 7009136208 bits, about 876 MB. Scaling the D=12
incremental peak of 1.87 GB by the work ratio would exceed
200 GB. This is a stress scenario, not a peak estimate.
No evidence yet shows an 8 GB fit at full degree. Check
intermediate sizes and retention before attempting the largest
pass. The direct recursion without sharing traverses over a
billion nonterminal calls on this pass. Do not use it there.

Preserve the 452380-byte schedule budget and 1 MiB target for
real evaluators and proofs, about 1.50 MB total additional
source. The target excludes literal output tables and any
duplicated pilot code. Repeated evaluation, memory retention
and the residual time budget are still open.
