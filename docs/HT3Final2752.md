# From the last internal batch through the HT3 root

The `Alias29.U2752.HT3.Last` proofs connect the [complete batch](HT3Loop2752.md)
on frame 2 to the [root search and return](HT3Root2752.md) on frame 1.
Keygen starts at `0x15f8` and signing at `0x5cb8`.

## Entry conditions and memory

The caller supplies `Loop.Input` on frame 2, including the available
record and pointer space. [Context](../src/HT3FinalRoot2752.lean)
specifies the root and saved link registers, the root's left child
pointer, and the already filtered right-child list above the current
allocation. Each pointer in that list must name an 8-byte aligned
32-byte span. No left-child output or root search result is an input.

[HT3FinalLists2752](../src/HT3FinalLists2752.lean) proves that all
left outputs are aligned. Reuse emits an earlier slot and insertion
emits the old END. Every survivor's flag is zero in the memory used
at root combine. The two child ranges now have the exact lengths
given by their USED fields. The transition also reconstructs the
saved 64-bit return address from two preserved 32-bit words.

## Execution and cost

[Reports](../src/HT3FinalState2752.lean) exposes the machine state
alongside the filtered list to the next oracle computation. This
matters because the contents of a new record depend on its reply.
[batch](../src/HT3FinalWalk2752.lean) proves that stronger simulation
using the checked turn, reply, twin marking and flag refresh lemmas.

[reach](../src/HT3FinalPair2752.lean) returns the first equal pair
in the resulting memory, or none on exhaustion. The machine returns
the selected limbs or zeroes and a matching status. The path retains
the child batch and exact root steps. In both images the number of
calls equals the number of blocks B and is at most the left output
capacity C. The total price through return is steps + 147B cycles.
For right length n, the step bound `limit` is the batch budget plus
`(8n + 6)C + 15`.

## Keygen compression bound

[run](../src/HT3FinalKeygen2752.lean) continues with the exact three
one-block root packets, public-key packing and successful HALT.
At least `limit + 98` fuel suffices. The output key is read back at
the submission's public-key offset. The total cycles from this PC
are bounded by `130(B + 3) + limit + 17C + 95`. Monotonicity of the
evaluated compression count gives at most C + 3 blocks at **any**
fuel, including runs truncated before termination.

[keygen_bound](../src/HT3FinalFrame2752.lean) derives C = 7,183
from the initialized OUT and STOP addresses `0x1303c0` and `0x1373fc`.
It requires the five static words in `Installed` to have survived
since initialization. The resulting bound is **7,186 blocks** from
the frame-2 full entry through the end of keygen. Earlier execution
must still reach this entry and establish its hypotheses. The
structural step bound here does not establish a contest cycle bound.
