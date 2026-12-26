# Loaded signer to the first parent seek

[HT3LaunchSigner2752](../src/HT3LaunchSigner2752.lean) connects the
signer [entry](../src/SignEntry2752.lean) to the
[HT3 prefix](HT3Launch2752.md). The namespace is
`Alias29.U2752.HT3.Launch`.

`loaded_signer` starts with any secret key, message and fixed answer
function at the contest loader. The first four instructions supply
the link, state base, zero tree index and original key buffer.
The interpreter then runs the leaf computation and first tip through
both empty scans. The endpoint has PC `0x5a3c`, x2 equal to
`0x18d0` and saved return address `0x1010`.

This prefix uses exactly 380,724 HASH blocks, at most 31,226,469
instructions and at most 89,047,881 cycles. The equality holds for
every amount of continuation fuel.

## Using the prefix with a paid path

`ShrincsGolf.Riscv.FixedSegment.of_prefix` extracts a path with the
interpreter's actual compression and residual charges at any finite
cut. Only an unfinished execution must supply the postcondition.
`segment` specializes it to the exact endpoint of a leaf run by
taking zero continuation fuel.

`tree` supplies the signer invocation premise of the paid scan proofs
from a continuation at this first parent. It adds 380,724 to the
continuation allowance. The remaining tree visits, their charges and
the selected return data are still needed.
