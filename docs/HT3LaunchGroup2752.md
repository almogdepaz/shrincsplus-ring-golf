# HT3 four-tip groups and the first comparison at frame 64

[Group.run_four](../src/HT3LaunchGroupFour2752.lean) executes a fresh
four-tip subtree in lazy mode. Its inputs are a loaded image, a live
seek at the leftmost tip and static layout checks. The heap must still
contain the required fields. Each tip and each of the two child pairs
uses modulus one. The final parent can use any supported modulus.
The same fixed answer function drives all seven HASH calls.

[Group.run_pair](../src/HT3LaunchGroupPair2752.lean) uses two
[72-instruction tips](../src/HT3LaunchGroupTip2752.lean), a
[39-instruction return and descent](../src/HT3LaunchGroupSide2752.lean)
and a [72-instruction parent join](../src/HT3LaunchGroupJoin2752.lean).
It costs 255 instructions, 696 cycles and three HASH blocks. The group
uses this iteration twice, with 57 instructions between pairs and 72
for the final join. Each stage carries the changed frame addresses,
earlier list slots, HASH ports and signer marks. The trace retains
both child runs and each stored record.

## Execution from frame 516

[Group.layout129](../src/HT3LaunchGroup1292752.lean) discharges the
layout checks from [the fifth seek](HT3LaunchFifth2752.md). The rows
below give cumulative costs from that seek. PC pairs show keygen
first and signing second.

| Event | PCs | Instructions | Cycles | HASH blocks |
| --- | --- | ---: | ---: | ---: |
| Seek 516 | `0x137c` / `0x5a3c` | 0 | 0 | 0 |
| Seek 517 | `0x137c` / `0x5a3c` | 111 | 258 | 1 |
| Resume 258 | `0x13c4` / `0x5a84` | 255 | 696 | 3 |
| Seek 518 | `0x137c` / `0x5a3c` | 312 | 753 | 3 |
| Seek 519 | `0x137c` / `0x5a3c` | 423 | 1011 | 4 |
| Resume 259 | `0x13c4` / `0x5a84` | 567 | 1449 | 6 |
| Resume 129 | `0x13c4` / `0x5a84` | 639 | 1668 | 7 |
| Match at 64 | `0x1508` / `0x5bc8` | 664 | 1693 | 7 |
| Miss at 64 | `0x137c` / `0x5a3c` | 664 | 1693 | 7 |

The last two rows are alternatives.
[Built.compare](../src/HT3LaunchGroupCompare2752.lean) takes exactly
25 instructions for either outcome. [Decision64.outcome](../src/HT3LaunchGroupDecision2752.lean)
relates the labels to the low 120 bits of the two actual replies,
reduced modulo 16. A match selects `0x3c3030` and `0x3c5790` in
`x17` and `x18`, keeps STEP one and saves CUR `0x3c3050`. A miss
advances STEP to two and clears CUR. Both records survive.

## Loader bounds

[Loaded.compare64](../src/HT3LaunchGroupLoaded2752.lean) uses
`1267 + k` instructions, `3178 + k` cycles and 13 HASH blocks from the
first seek on frame 256, with the earlier `k ≤ 30`.

| Theorem | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: |
| `keygen_compare64` | 29,277,774 | 87,099,861 | 380,737 |
| `signer_compare64` | 31,227,766 | 89,051,089 | 380,737 |

The signer retains all 389,340 mark witnesses. The proof ends before
the frame 64 insertion on a match or the next seek on a miss.
