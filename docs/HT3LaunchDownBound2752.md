# Keygen costs at the frame 514 seek

[keygen_next_tip_blocks](../src/HT3LaunchDownBound2752.lean) chooses
the actual loaded state and frame-514 state for each secret key and
answer function. `TipPrefix` carries the prefix run, its instruction
count i and cycle count j with the bounds above, the original
`Loaded` snapshot and the matching `NextTip` trace.

* `TipPrefix.atCut` proves that exactly i fuel yields an unfinished
  execution at the witnessed frame-514 state with j cycles and
  exactly 380,726 blocks.
* `TipPrefix.short` uses monotonicity to bound every fuel amount
  through i by j cycles and 380,726 blocks. This bound holds
  independently of the rest of the tree.
* `TipPrefix.resume` gives the exact execution at any fuel at least
  i by charging the prefix to the run from frame 514 with the
  remaining fuel.

`TipRemainder` requires a run from that same tip to one of the
[six verified tails](HT3LaunchBound2752.md), with its block cost and
the tail allowance inside the remaining budget. `TipPrefix.blocks`
then gives **380,726 + budget** for every fuel amount. The traversal
from the third tip to such a tail still needs to be established.
