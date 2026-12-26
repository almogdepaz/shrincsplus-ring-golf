# The official run after all 412 HT3 leaves

[LeafRunSplit2752](../src/LeafRunSplit2752.lean) applies the
[leaf call results](LeafTreeRun.md) to `images2752.run` for arbitrary
keys, messages and fixed HASH answers. Both executions start in their
actual loader states. For signing this includes the four instructions
before the tree call at `0x5808`.

| Theorem | Resume PC | Instructions used | Cycles used | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| `LeafAll.keygen_split` | `0x117c` | 29,215,308 | 87,035,337 | 380,723 |
| `LeafAll.signer_split` | `0x583c` | 31,165,300 | 88,986,565 | 380,723 |

The same state supplies the returned leaf records, packet ports and
the remaining execution. `Split.output` reads the final result on
success and returns no output on failure or fuel exhaustion. In every
case the prefix cycles and blocks are charged.

## Fuel and the cycle condition

The interpreter starts with 2³⁶ instructions of fuel. Resume it with
that number less the instructions already used. The strict cycle
condition instead subtracts the cycles spent.

| Program | Remaining instruction fuel | Remaining execution must use fewer cycles than |
| --- | ---: | ---: |
| Keygen | 68,690,261,428 | 68,632,441,399 |
| Signer | 68,688,311,436 | 68,630,490,171 |

`Split.cycle_limit` states the exact equivalence. For an inclusive
compression limit, `Split.compression_limit` requires the prefix to
fit and charges the suffix against the difference. The first condition
also handles limits below 380,723, where natural subtraction gives zero.

These reductions still require bounds for the remaining execution.
