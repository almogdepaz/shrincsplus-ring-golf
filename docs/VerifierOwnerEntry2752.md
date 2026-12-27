# Exact HASH count up to the owner opening

[RingCost.from_loader](../src/VerifierOwnerEntry2752.lean) starts with
the 2,752-byte verifier image and any fixed HASH function. It assumes
the message digest passes the gate and the signature unpacks at the
profile selected by that digest. Execution reaches PC 7260 with the
two ordered owner inputs and the records from
[the ring walk](VerifierRingWalk2752.md). The equality holds for any
remaining fuel and retains the same HASH function.

## Why the total is constant

[RingCost.split](../src/VerifierRingCost2752.lean) uses
`Alphabet.sum147`. Write `d` for digit 46 of the accepted digest.
The 46 sibling chains together take `147 - d` calls. The last digit
contributes only to the [guard chain](VerifierLoadedGuard2752.md),
which takes `d + 13` calls. The caps of rows 0 through 44 sum to 339.
Each of those rows also takes one pair call.

| Segment | HASH blocks |
| --- | ---: |
| [Loader and unpack](VerifierUnpack2752.md) | 1 |
| Forward rows and guard | d + 13 |
| Sibling chains | 147 − d |
| Lower owner chains | 339 |
| Pairs | 45 |
| Total through PC 7260 | 545 |

## Execution cost

The walk after the guard uses at most `16099 - 25*d` instructions.
This counts the longer of the two child orders at every row and one
extra instruction for the row-one nonce. Adding the forward pass and
guard costs at most `1010 + 27*(d + 13) + 1` more. Since `d ≤ 22`,
[RingCost.ring](../src/VerifierOwnerEntry2752.lean) bounds the segment
from PC 6496 by 17,505 instructions and 18,593 ordinary cycles.
Charging 130 cycles per block adds 70,720 cycles for its 544 calls.

| Segment | Maximum instructions | Maximum charged cycles |
| --- | ---: | ---: |
| Loader through PC 6496 | 61,021 | 96,016 |
| PC 6496 through PC 7260 | 17,505 | 89,313 |
| Total through PC 7260 | 78,526 | 185,329 |

The result ends before the owner opening. It leaves later path
processing and the final acceptance decision to the continuation.
