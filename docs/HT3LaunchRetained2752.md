# HT3 signer marks at the first parent

[HT3LaunchRetained2752](../src/HT3LaunchRetained2752.lean) proves
`HT3.Launch.signer_retained`. Starting at `0x5808` with x11 zero and
the stated key buffer, the same fixed HASH drives all 412 leaves and
the first tip. The proof returns the [launch witness](HT3Launch2752.md)
and a [retained range](LeafRetained.md) for all 389,340 marks.
No initial contents of either mark bank are assumed.

| Boundary | Signer PC | Instructions from entry | Cycles from entry | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| Return from the leaf builder | `0x5818` | 31,165,287 | 88,986,552 | 380,723 |
| First record stored | `0x5c74` | ≤ 31,226,436 | ≤ 89,047,848 | 380,724 |
| First parent seek | `0x5a3c` | ≤ 31,226,465 | ≤ 89,047,877 | 380,724 |

`Loaded.mark_prefix` recovers the leaf builder's mark witnesses from
`Loaded.trace`. It also uses `Parent.keep` to show both empty scans
preserve the marks. The existing `Stored` predicate describes the
record and the fields needed by the scans. It does not constrain
the rest of memory.

`FirstEntry.exact_run_frame` fills that gap for the actual execution.
It derives preservation at every address at or above `0x4bbb70`, the
end of the first 32-byte record. The packet, setup and frame writes
all lie below this address. The mark bank starts at `0x830000`.
`Launch.first_tip` gives the exact execution up to the record and
the ordinary instructions that follow. The twin and sibling scans
together take at most 29 instructions.

`signer_retained` records the runs and the retained ranges at all
three boundaries. For any valid leaf, chain and step, applying
`Retained.all_marks` to the final range identifies the live registers
before the store and supplies execution witnesses on each side of
that point. Reaching the reveal from this parent still requires the
rest of the tree and signer path to preserve the selected records.
