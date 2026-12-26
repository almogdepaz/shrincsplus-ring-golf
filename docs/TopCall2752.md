# HT3 call and return in the 2,752-byte images

[TopCall2752.lean](../src/TopCall2752.lean) and
[TopReturn2752.lean](../src/TopReturn2752.lean) check two instruction
ranges from [the shared tree generator](../generators/ht3_image_2752.py).
The `Alias29.U2752.TopCall.keygen` and `signer` theorems check the same
13 entry words and 15 exit words against each actual image. The proofs
use offsets from the tree's first instruction.

| Boundary | Keygen PC | Signer PC |
|---|---:|---:|
| Caller's return address | `0x1020` | `0x1010` |
| Tree entry | `0x1148` | `0x5808` |
| Leaves | `0x1744` | `0x5e04` |
| Return from leaves | `0x1158` | `0x5818` |
| Start of frame setup | `0x117c` | `0x583c` |
| Batch | `0x15fc` | `0x5cbc` |
| Offer | `0x1708` | `0x5dc8` |
| Selected | `0x1710` | `0x5dd0` |
| Miss | `0x1728` | `0x5de8` |
| Reload link and return | `0x173c` | `0x5dfc` |

## Calling leaves and preparing a packet

`Code.call` takes four cycles. It saves x1 at `0xb2000` and the tree
index in x11 at `0xb2008`, then links to the leaf routine. `Leaves.seed`
identifies the words at 24 and 16, concatenated in that order, with the
high 128 bits of the supplied key. `keygen_leaves` includes the eight
instructions from [the keygen loader](../src/KeygenImageChecks.lean).

From the leaf return PC, `Code.ports` takes nine cycles. It writes the
32-bit cap 1 at `0xb2010`, preserving the upper half of the word, and
copies the saved tree index into the packet at `0x2008`. Its result
includes the hash mode, source, length, destination and a frame for
the other registers and memory. The tree index must survive the leaves
for that copy to contain the original index. The caller's saved link
must survive until the final reload.

## Offer and return

`Code.offer` returns to batch exactly when x7 is zero and x26 is nonzero.
It takes one cycle if x7 is nonzero and two otherwise. On a terminal
offer, `Code.accept` includes the following eight cycles, loading four
limbs from x17 and x18, setting x10 to one and returning. Each pointer
must support two aligned 64-bit loads. `fits_of_bounds` supplies this
from alignment and room for 16 bytes. `Code.miss` clears the four limbs
and x10, then returns in seven cycles total. Both paths require x3 to
point to the control area and the saved link to be present. Neither
path changes memory. `signer_return` exposes x2, x17, x18 and the status
at the signer's return PC.

For [keygen](KeygenImage2752.md), `keygen_selected` and `keygen_miss`
compose with the existing root and packing proof. Including the return
code from the selected or miss PC, they use three one-block calls and
at most 102 or 101 ordinary cycles respectively, excluding HALT.
`keygen_local` also includes the caller and allows two cycles for the
offer. It constructs [Keygen.Local](../src/Keygen2752.lean) with 12
ordinary entry cycles and 104 ordinary finalization cycles. Its remaining
input is a bounded simulation from the first leaf to the terminal offer
or miss. That simulation must justify the selected values, pointer
bounds and saved link. The leaf computation, frame setup, pair search
and their costs remain open.

## First group from the callers

[TopFirstGroup2752](../src/TopFirstGroup2752.lean) connects the entry
proof to the [ordered PRF calls](TreeLeafPrf2752.md). Both intervals
reach the first coefficient with all 13 answers in memory. They use
the high 128 bits of the key as the seed. The saved link and zero tree
index survive at `0xb2000` and `0xb2008`.

| Theorem | Start | End PC | Instructions | Cycles | Queries | Blocks |
|---|---|---|---:|---:|---:|---:|
| `keygen_first` | Loaded keygen | `0x17fc` | 130 | 1,813 | 13 | 13 |
| `signer_first` | HT3 entry `0x5808` | `0x5ebc` | 122 | 1,805 | 13 | 13 |

The keygen result takes any secret key and the other two images.
The signer result needs the tree entry PC, zero index in x11 and the
key in the input buffer. In both cases the postcondition also records
the return PC in x1 and the preserved stack value in x2.

Run `lake build +TopFirstGroup2752 +TopReturn2752` to check the two ends
of this execution. The coefficient loop and the intervening tree
simulation are separate obligations.
