# From leaf handoff to frame 514 in the official runs

[HT3LaunchOfficial2752](../src/HT3LaunchOfficial2752.lean) connects
[the leaf handoff](LeafRunSplit2752.md) and [the frame-514 seek](HT3LaunchDown2752.md)
under a single key, input and fixed HASH function.

The two prefixes were proved separately. `between` uses the higher
block count at the second endpoint to show that its instruction
count is strictly larger. It then cancels the first prefix from
the interpreter equalities at arbitrary remaining fuel. This proves
a run between the particular states with the exact differences in
instructions, cycles and HASH blocks.

| Program | First PC | Second PC | Extra instructions at most | Extra cycles at most | Extra blocks |
| --- | --- | --- | ---: | ---: | ---: |
| Keygen | `0x117c` | `0x137c` | 61,396 | 61,837 | 3 |
| Signer | `0x583c` | `0x5a3c` | 61,396 | 61,837 | 3 |

`keygen_from_ports` and `signer_from_ports` each supply both
`LeafAll.Split` proofs for the same official run, including its
final output and cost equations even on failure. The signer result
also retains the witnesses for all 389,340 marks. The second
execution resumes before testing frame 514. Its cost remains open.
