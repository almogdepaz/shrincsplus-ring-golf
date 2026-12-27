# From verifier entry to the first HT0 draw

[LoadedPath.from_loader](../src/VerifierLoadedPath2752.lean) reaches PC
8188 from the loaded 2,752-byte verifier. It assumes the digest passes
its test and the signature unpacks at the profile selected by that digest.
The companion images, input and fixed HASH function are otherwise
arbitrary. The namespace is `Alias29.U2752.Verifier.LoadedPath`.

## Owner opening and climb

[to_root](../src/VerifierLoadedRoot.lean) combines the
[545 blocks through the ring](VerifierOwnerEntry2752.md) with the
[typed owner opening](VerifierRootWords2752.md). At PC 7464 the machine
has used **546 blocks**, at most 78,577 instructions and 114,532
ordinary cycles, or 185,512 charged cycles. The unpacked fields,
direction, saved route count and initial cursor establish
`Parent.Ready` for the selected profile.

[masks and merge](../src/VerifierOwnerMerge.lean) prove that every
owner record uses the masked branch. For each repeating edge the
verifier recovers the sibling, orders the two nodes by the low
direction bit and issues the kind-6 `PathMerge.circuit` query. Its
address uses the packed position, the halved index and the current
height. [climb](../src/VerifierOwnerClimb.lean) computes the parent
from each reply of the same HASH function. The final record supplies
the second child for the draw and costs no additional HASH.

[AtDraw](../src/VerifierLoadedDraw.lean) identifies the four child
limbs and both zero high bits with the computed `labels`. It keeps
the [owner handoff](VerifierParent2752.md), x23 at layer zero, x4 at
row zero, x24 at the first HT0 path record, all decoded fields and
moduli, inputs, row positions, route, nonce, rank bank, metadata and
image data. The draw itself starts at the next instruction.

## Costs and fuel

Let `n` be the number of repeating edges, equal to three plus the
two short-path bits. Let `j` count odd directions across all `n+1`
records, including the handoff. From PC 7464 to PC 8188 the exact
cost is `61*n + 26 + j` instructions, `72*n + 35 + j` ordinary cycles
and `n` blocks. [prices](../src/VerifierLoadedPath2752.lean) bounds
the whole prefix from PC 4096, charging 130 cycles per block.

| Profile | Maximum instructions | Maximum ordinary cycles | Exact blocks | Maximum charged cycles |
|---|---:|---:|---:|---:|
| 0 | 78,790 | 114,787 | 549 | 186,157 |
| 1 | 78,852 | 114,860 | 550 | 186,360 |
| 2 | 78,852 | 114,860 | 550 | 186,360 |
| 3 | 78,914 | 114,933 | 551 | 186,563 |

`Unary.Run.execute` resumes the verifier with any remaining fuel at
the draw. [shorter](../src/VerifierLoadedFuel.lean) proves that every
shorter prefix stays unfinished and within the same charges.

For unrestricted inputs, `halt` covers the failed digest test at PC
4380 and failed unpack at PC 6492. These exits take one block and at
most 96,019 charged cycles. `all_inputs` gives a single `FixedSegment`
with 551 blocks and 114,933 ordinary cycles. Only a successful parse
reaches its continuation. The later layers and acceptance decision
remain outside this prefix.
