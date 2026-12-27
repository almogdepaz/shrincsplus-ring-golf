# One tree segment in the 2,752-byte verifier

[PathFull](../src/VerifierPathFull2752.lean) covers the RV64 image from
tree entry at PC 11008 through the next draw at PC 8188 or a final
exit. The namespace is `Alias29.U2752.Verifier.PathFull`.

## Reference

The [pure functions](../src/VerifierPathFullModel.lean) take one fixed
HASH function `h`, a typed signature `sig : Wire.Sig2752 k`, the leaf
and tree words `lf` and `tree`, and the leaf and sibling nodes `x` and
`y`. A report gives an optional value, instruction count, ordinary
cycles and HASH blocks. Its total cycles include 130 per block.

* `climb h sig l lf tree x y` computes the [first parent](../src/VerifierTreeHeadPacket.lean)
  and the [repeating parents](VerifierPathFold2752.md). The final
  direction is the adjusted leaf index shifted right once for the first
  edge and once for each repeating edge.
* `lower h sig i lf tree x y` for `i : Fin 3` checks the last sibling,
  then returns the two children ordered by that direction.
* `top h sig lf tree x y m pk` uses the token `m` and public key `pk`.
  If the final candidate is in range, the result is the computed key,
  including when it differs from `pk`. A failed range check at any
  point gives `none` and skips all later queries. By `accepts_iff`,
  the result equals `some pk` exactly when the climb completes, the
  candidate is in range and the computed key matches.

## Machine correspondence

Both [lower_run](../src/VerifierPathFullLower.lean) and
[terminal](../src/VerifierPathFullTop.lean) require
[PathBudget.Tree](../src/VerifierPathTree.lean) for the initial PC,
table, saved cursor, control row, layer and deep or shallow selection.
[TreeHead.Inputs](../src/VerifierTreeHeadPacket.lean) relates x26, x27,
the current node in x21:x20 and the sibling at 4416 and 4424 to the
reference inputs. The leaf word must be below 4096.

On HT0 through HT2, a returned pair gives `Next` with the actual
`Order.PairAt`, bounds on both children, `PathBudget.Draw` for the
following layer and preservation of every word outside `[4096,4192)`
from tree entry. `Next.cursor` gives x24 and the loaded table.
[Unary.Run](../src/VerifierUnaryReply.lean) charges exactly the report
before any continuation. If the result is absent, `Rejected.execute`
gives failure with x10 equal to 1 at PC 11444 for a repeating read
or PC 11884 for the handoff.

On HT3, `terminal` also needs field 139 at 12608 and 12616, the token
at 4384 and the key at 32 and 40, all at tree entry. It carries those
values through the first parent into the [final checks](VerifierPathLast2752.md).
The exit is success exactly for `some pk` and failure otherwise. The
theorem gives x10, total cycles and compressions on both outcomes.
All complete executions allow arbitrary extra fuel, including zero.

## Costs and scope

`lower_limits` and `top_limits` bound ordinary cycles and blocks by
the corresponding [tree allowances](VerifierPathBudget2752.md) on
every branch. A returned pair or a computed key uses the exact block
count below. Here `a = k % 2` and `b = k / 2`.

| Tree | Ordinary cycle bound | Blocks on completion |
|---|---:|---:|
| HT0 | 676 | 8 |
| HT1 | 883 − 70a | 9 − a |
| HT2 | 743 | 8 |
| HT3 | 838 − 70b | 11 − b |

Each segment fits in 2,500 instructions and 2,500 total cycles.
The draw, chains and leaf computation before tree entry, and the
continuation after a lower handoff, are outside this segment.
