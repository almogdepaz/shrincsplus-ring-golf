# The first parent insertion from both loaders

[HT3LaunchInsert2752](../src/HT3LaunchInsert2752.lean) continues
the [first matched pair](HT3LaunchPair2752.md) in frame 256.
The same fixed answer function drives the leaf computation, both
tips and the new parent record.

## Pair and scan

`Loaded.first_insert` starts at the first parent seek. It uses the
original left START carried through the END update. Both labels are
zero, and the stored cursor advances past the left record.
`Loaded.first_table` supplies the HASH ports, the empty frame 256
table with modulus one, and the separation between its first record
and the signer mark bank.

The parent request uses the actual `pairWords` of the matched state.
The HASH and record write take 43 instructions and 190 cycles. With
no previous records, the twin scan takes at most eight more ordinary
instructions. The new END advances by 32 bytes. Mode zero selects
the resume branch at `0x13c4` in keygen or `0x5a84` in signing.

## Complete prefix

Including the right draw and the partner comparison, the segment
from the first seek takes at most 170 instructions, 464 cycles and
two single-block calls. The following totals include the loader.

| Theorem | At most this many instructions | At most this many cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_insert` | 29,276,647 | 87,097,117 | 380,726 |
| `signer_insert` | 31,226,639 | 89,048,345 | 380,726 |

The run permits any amount of continuation fuel. The signer also
retains witnesses for all 389,340 marks at the new endpoint. Further
draws, ancestor processing and the final tree return remain separate.
