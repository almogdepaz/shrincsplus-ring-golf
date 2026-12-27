# Repeating parent edges in the 2,752-byte verifier

[VerifierParent2752](../src/VerifierParent2752.lean) covers the
[owner and hypertree climbs](../src/VerifierImagePath.lean) from the
first repeating sibling load. The namespace is
`Alias29.U2752.Verifier.Parent`.

| Path | Reader PC | HASH | Reduction | Save and branch | Fall-through |
|---|---:|---:|---:|---:|---:|
| Owner | 7464 | 7836 | 7840 | 7880 | 7896 |
| Hypertree | 11264 | 11636 | 11640 | 11680 | 11696 |

## One edge

[`packet` and `sim`](../src/VerifierParentStep.lean) require a
[reader entry](VerifierSibling2752.md) at one of the repeating sites
and the successful low-part test `Sibling.Good`. The query uses the
[ordered children](VerifierOrder2752.md) recovered from that record,
the shifted index and the original address registers. `sim` relates
the machine to exactly one `hQuery` and identifies the next state for
every possible reply.

[`reduce`](../src/VerifierParentReduce.lean) runs the ten words of
[`PathMerge.reduce`](../src/PathMergeCode.lean) in place. They take
13 ordinary cycles. If `a` is the answer, the parent's value is the
low 120 bits of `a` plus `2^120` times the third 64-bit word modulo
131. It is strictly below `131 * 2^120`.

[`resume`](../src/VerifierParentBranch.lean) includes the next four
instructions. The parent is now in x20 and x21, low limb first. The
unsigned branch returns to the same reader exactly when incremented
x28 is below x25. Otherwise execution falls through. At either PC,
x22 is halved, x24 advances by 32 and all registers outside x5 through
x17, x20 through x22, x24 and x28 are preserved. Memory outside bytes
4096 through 4191 is unchanged.

| Route | Instructions | Ordinary cycles | Total cycles | HASH blocks |
|---|---:|---:|---:|---:|
| Masked, even x22 | 61 | 72 | 202 | 1 |
| Masked, odd x22 | 62 | 73 | 203 | 1 |
| Split and insert, even x22 | 92 | 139 | 269 | 1 |
| Split and insert, odd x22 | 93 | 140 | 270 | 1 |
| Split and reject, including HALT | 46 | 91 | 91 | 0 |

The last row follows from `Sibling.Entry.halt`. The one-edge
`segment` includes rejection and needs no low-part test premise.

## Loop and exits

[`Ready s sig i n`](../src/VerifierParentRecords.lean) uses the following
inputs at the repeating reader.

* `Loaded` gives the field and modulus of each of the 36 unpacked
  path records, as in [`Combine.Done.path_field`](VerifierCombine2752.md).
* x24 points at `0x5000 + 32*i`, and `i + n ≤ 36`.
* The unsigned natural values satisfy `x28 + n = x25`.

For positive `n`, [`Ready.loop`](../src/VerifierParentLoop.lean) gives a
`Segment` for the entire do-while loop. Every continuing run ends at
the fall-through PC with x28 equal to x25, x22 shifted right by `n`,
x24 pointing at slot `i+n`, the final parent in x20 and x21 and the
whole table intact. The budget allows `n` HASH blocks. The ordinary
cycle bound `budget` sums the profile and direction costs in the
table above and is at most `140*n`. Rejection and fuel cutoffs are
covered throughout. The exact query simulation is for one edge.

[Exit dispatch](../src/VerifierParentExit.lean) and the
[composed segments](../src/VerifierParent2752.lean) handle three cases.

* `Ready.owner_draw` consumes slot `j = i+n < 36` at PC 7896.
  After reading and ordering, three instructions initialize layer zero.
* `Ready.next_draw` assumes x23 holds a layer `l < 3` and x4 points
  at `Verifier.rows + 272*l`. Two instructions dispatch to PC 11704,
  which consumes slot `j = i+n < 36`. After reading and ordering, four
  instructions advance to layer `l+1`.
* `Ready.terminal` assumes x23 is 3, field 139 is stored at 12608 and
  12616, the token at 4384 and the original key at 32 and 40. Six
  instructions skip the extra slot and reach PC 12000. The
  [top edge](VerifierTop2752.md) and [comparison](VerifierCompare2752.md)
  then run to HALT. The complete bound from the repeating reader is
  `n+3` blocks and `budget + 201` ordinary cycles.

The first two segments reach the draw at PC 8188 without another HASH.
`Drawn.frame` preserves the table and places x24 at slot `j+1`.
Establishing the initial reader state and executing the next draw
remain caller responsibilities.
