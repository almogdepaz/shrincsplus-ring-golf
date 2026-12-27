# Leaving a completed climb in the 2,752-byte verifier

[VerifierPathLast2752](../src/VerifierPathLast2752.lean) covers the
dispatch at PC 11696 through the next draw or HALT. The namespace is
`Alias29.U2752.Verifier.PathLast`.

[Climb](../src/VerifierPathHandoff.lean) starts with a [completed
loop](VerifierParent2752.md) from reader state `s` to state `t` for
the [group](VerifierPathBudget2752.md) of layer `l`. At `s` the PC is
11264 and x23 holds `l`. At `t` the current node `x` is x21 concatenated
with x20 and the remaining direction `dir` is x22. All costs below
start at `t`. Paired counts give even and odd directions in that order.

| Route | End PC | Instructions | Cycles | HASH blocks |
|---|---:|---:|---:|---:|
| HT0–HT2, low field rejected | 11884 | 48 | 93 | 0 |
| HT0–HT2, next draw | 8188 | 60 / 61 | 105 / 106 | 0 |
| HT3, candidate rejected | 12208 | 59 | 92 | 0 |
| HT3, keys equal or unequal | 12588 | 146 / 147 | 590 / 591 | 3 |

The endpoints include HALT wherever the machine stops. The comparison
cycles include 130 cycles per HASH block.

## HT0 through HT2

`moduli` proves that the handoff record after these climbs has modulus
124, 78 or 90 respectively in every profile. If that modulus is `m`
and the signature record is `q`, the formulas are

```
low     = m * (q / 131) + x % 2^120 % m
sibling = low + (q % 131) * 2^120
```

`Climb.reject` gives failure with x10 equal to 1 and all memory
unchanged if `low ≥ 2^120`. Otherwise `Climb.next_draw` requires x4 at
`s` to point at the original layer's control row. It gives
`PathBudget.Draw` for the next layer, preservation of all memory from
`t`, and `Order.PairAt` for `children`. The current child comes first
on an even direction. Both children are below `131 * 2^120`.
`Climb.resume` gives the execution equality for any fixed answer
function and remaining fuel.

## HT3

`Climb.top_entry` requires signature field 139 at 12608 and 12616,
the digest token at 4384 and the supplied key at 32 and 40 in `s`.
It takes six instructions to the [top edge](VerifierTop2752.md) with
the same current node and direction. `Climb.top_reject` gives the pure
failing execution at PC 12208 when the candidate is out of range.

`Climb.terminal` proves success exactly when `Last.candidate` is below
`131 * 2^120` and the [ordered root](VerifierCompare2752.md) computed
by `calculated` equals the supplied key. It also proves the converse
failure condition, x10, key preservation and the exact cycle, block
and query counts for any fixed answer function and extra fuel.
`Climb.before_halt` leaves the machine at the HALT instruction with one
cycle remaining when fuel is one instruction short, including when
the candidate fails its range test.
