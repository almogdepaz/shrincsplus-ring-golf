# Continuing the HT3 lazy comparison at frame 64

[Group.route](../src/HT3LaunchRoute2752.lean) follows both outcomes of
[the first label comparison](HT3LaunchGroup2752.md) under the same
fixed HASH. `Route.replies` proves that this continuation uses one
additional HASH block exactly when the replies that generated the
first records of frames 128 and 129 have equal labels modulo 16.

## Miss

[Decision64.retry](../src/HT3LaunchRetry2752.lean) follows STEP two,
CUR zero at frame 64. The low STEP bit selects the left child. Frame
128 has already emitted its first pair. Its cursor `0x48f470` is
exactly one slot past the left START `0x48f450`. The machine reloads
the drawn label at the right START `0x48f7f8`, finds no more partners,
advances STEP to two and clears CUR. It requests the next record at
frame 256, where END is `0x48f470` and the list still has room.

[DrawRow.drain](../src/HT3LaunchDrain2752.lean) proves this exhausted
STEP-one transition for a nonroot lazy internal node. It takes 30
instructions and changes only the STEP/CUR doubleword in memory.
`DrawRow.down` takes 18 instructions at any STEP with zero child
offset and a cleared cursor. [Decision64.refill](../src/HT3LaunchRefill2752.lean)
recovers the two child STARTs from their earlier insertions. Only
LIMIT and the left link need their original heap values for `draw_row`.

## Match

[Decision64.next](../src/HT3LaunchMatched2752.lean) inserts the parent
record at `0x321030`, with children `0x3c3030` and `0x3c5790`, and
sets END to `0x321050`. The return to frame 32 consumes its STEP-zero
draw. The next four descents leave the record and pending left label
available for the right subtree.

## Costs

The rows below are cumulative from the end of the comparison. The
miss starts at seek, the match at `0x1508` / `0x5bc8`. PC pairs show
keygen first and signing second.

| Branch | Event | PCs | Instructions | Cycles | HASH blocks |
| --- | --- | --- | ---: | ---: | ---: |
| Miss | Seek 128 | `0x137c` / `0x5a3c` | 18 | 18 | 0 |
| Miss | Seek 128 again | `0x137c` / `0x5a3c` | 48 | 48 | 0 |
| Miss | Seek 256 | `0x137c` / `0x5a3c` | 66 | 66 | 0 |
| Match | Resume 64 | `0x13c4` / `0x5a84` | 47 | 194 | 1 |
| Match | Seek 32 | `0x137c` / `0x5a3c` | 68 | 215 | 1 |
| Match | Seek 65 | `0x137c` / `0x5a3c` | 86 | 233 | 1 |
| Match | Seek 130 | `0x137c` / `0x5a3c` | 104 | 251 | 1 |
| Match | Seek 260 | `0x137c` / `0x5a3c` | 122 | 269 | 1 |
| Match | Seek 520 | `0x137c` / `0x5a3c` | 140 | 287 | 1 |

[The loader theorems](../src/HT3LaunchRouteLoaded2752.lean) keep the
prefix and branch costs separate. Both endpoints carry a live heap.
The signer retains all 389,340 mark witnesses.

| Theorem | Branch | Maximum instructions | Maximum cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| `keygen_route64` | Miss | 29,277,840 | 87,099,927 | 380,737 |
| `keygen_route64` | Match | 29,277,914 | 87,100,148 | 380,738 |
| `signer_route64` | Miss | 31,227,832 | 89,051,155 | 380,737 |
| `signer_route64` | Match | 31,227,906 | 89,051,376 | 380,738 |

Further execution needs the resumed STEP and cursor at frame 256 on
the miss path, or the next group starting at 520 on the match path.
