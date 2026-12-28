# Reachability over the high-load menu bank

Run the [count check](scripts/warm_prune_counts_2752.py) over
the 314 shared passes of [the bank](WarmMenuShare2752.md).
For a terminal hit the minimum degree is zero. At an impossible
state use D+1 where D is the root degree allowance. Otherwise
minimize the child's minimum plus the number of pushes to it.
For a repeated push only j≤D need be considered. Each edge
lowers the level or decreases residual, so these minima are
well defined. Inducting over this order identifies the threshold
test with the support mask of [the live bank](WarmProduction2752.md).

From all roots at allowance D, descend only while the allowance
meets the minimum. Count distinct triples (level,residual,allowance)
for the separate calculation. For the merged count retain only
the largest allowance at a given level and residual. This is
sufficient because a larger projection supplies every smaller
one by truncation, and every edge used at lower allowance is
also reached at higher allowance. Use only the same load, slot,
pad, fresh choice and near or far choice within a pass.

| Calculation | Nonterminal states | Children considered | Children retained |
|---|---:|---:|---:|
| Shared passes before trimming | 98987 | 504088 | — |
| Trimmed, separate allowances | 242934 | 1019970 | 800938 |
| Merged front | 47947 | 267052 | 204457 |
| Merged rear | 17154 | 80721 | 63573 |
| Merged total | 65101 | 347773 | 268030 |

At the three live roots the original 319+133+361=813 nonterminal
states give 2574 immediate terms. Trimming leaves 55 triples and
121 retained edges. Merging further leaves 53 states and 117
edges. The high-load saving is smaller. Using the separate recursion
everywhere would increase total distinct evaluations even with a
perfect cache keyed by the full triple.

One way to merge without a table of literal decisions is to
propagate demand masks from larger allowances to smaller ones.
At each level start with requests from its parent and any roots.
For single actions shift requested residuals down by each v
and decrease allowance by one. For repeated actions propagate
to the next level at zero cost and continue shifting the current
request stream by h per additional push, down one allowance
per shift. A nonpositive residual contributes the terminal
row directly. Intersect the requested positions with the
corresponding support mask and keep the highest requested
allowance for each positive residual. A production evaluator
must actually share those computations before using the merged
count as a timing model.
