# Fixed input bounds at an owner opening

The [lower calls](../src/SignHeadCalls.lean) and
[owner frames](../src/SignHeadTransfer.lean) connect the
[signer triples](SignerHeadTrail.md) to the pre-offer
`OwnerFinish.SourceBounds` condition.

## Lower execution

`VisitData.Runs.framed` uses the existing first-tip execution,
leaf and remaining search hypotheses. The report and the packer
and path frames all refer to its actual return. This yields
`Runs.saltCalls` and `Runs.headCalls` without extra frame assumptions.
The latter supplies `Runs.to_head` from the paying PC to the first
owner seek or an earlier retry. `Endpoint` retains the actual debit.
The allowance is

```
w.total + 3316765 + RingRows.price (height p).value.toNat 44
```

The constant covers five initial tip blocks plus the three offer
limits. `w.total` includes the leaf work and remaining search.
These statements do not discharge the lower search obligations.

## Ten fields

[HeadTrail.fits](../src/SignHeadLimits.lean) obtains the salt bound
from the live scan and the decoded blank words. It requires bounds
on the opposite quotient, each selected nonce and the four initial
sibling labels. Their bounds are `131 * 2^width` in wire order.

| Layer | Width | Divisor | Quotient capacity |
|---|---:|---:|---:|
| HT0 | 120 | 54,398 | 1,263 × 2¹⁰¹ |
| HT1 | 119 | 55,563 | 1,237 × 2¹⁰⁰ |
| HT2 | 119 | 55,713 | 1,233 × 2¹⁰⁰ |
| HT3 | 120 | 55,304 | 1,242 × 2¹⁰¹ |

The result bounds field 0, fields 134–137 and fields 139–143
in every profile. The two upper words of the remaining nonce at
138 are already zero.

## At the offer

[Earlier](../src/SignHeadSources.lean) leaves 110 fixed bounds at
the original seek. They cover the guard, fields 4–47 and 69–133.
`OwnerInputs.sources` takes a preserving interval from there to
the callback. The two menu marks, the low word of the owner's nonce
and the 54 alternatives for each of the 21 HT0 chains are checked
against the actual opening state. The owner pointers can therefore
be installed after the seek. The resulting source bounds require
no assumption about the winning HASH reply.
