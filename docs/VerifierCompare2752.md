# The final 79 verifier instructions

[VerifierCompare2752](../src/VerifierCompare2752.lean) proves the
public-key comparison through HALT on the [2,752-byte verifier
image](VerifierImage2752.md). The namespace is
`Alias29.U2752.Verifier.Compare`.

## Entry

`Entry.of_initial` asks the caller to reach PC 12276 with the first
node in x12 and x13, the second in x15 and x16, low limb first. The
two words at byte addresses 32 and 40 must still match the public key
loaded from the verifier input. The preceding path must establish
these facts, including the choice and order of the two nodes.
The suffix does not require a separate assumption about instruction
fetches or a precomputed key.

## Result and cost

For any fixed answer function and at least 79 instructions of fuel,
`Entry.execute` compares the supplied key with
[`Alias29.Images.Pk.root`](../src/Alias29PkQueries.lean) applied to
that ordered pair under the same answer function. Equality gives
success and x10 = 0. Inequality gives failure and x10 = 1. Both paths
preserve the supplied key. The computed key occupies the two scratch
words at 4160 and 4168 before comparison.

| Entry PC | Action | Instructions | Cycles | HASH blocks |
|---:|---|---:|---:|---:|
| 12276 | [Root merge and two repeats](../src/KeygenRootPackets.lean) | 35 | 431 | 3 |
| 12416 | [Pack the last reply](../src/RootPackSteps.lean) | 34 | 49 | 0 |
| 12552 | [Compare both words and halt](../src/KeyExitSteps.lean) | 10 | 10 | 0 |
| | **Total** | **79** | **490** | **3** |

`Entry.sim` matches the actual requests to the three one-block
queries in the root computation. The 490 cycles include 390 for HASH.
`Entry.at_78` shows that the machine is still unfinished at 489 cycles
with the final HALT pending.

`finish` supplies the last stage of [`VerifyStages.Tail`](../src/VerificationStages.lean)
for the entry condition above. `Entry.within` bounds every prefix,
including an early fuel cutoff, by three blocks and 100 ordinary
cycles. The costs start at the ordered pair. They exclude the earlier
verifier stages.
