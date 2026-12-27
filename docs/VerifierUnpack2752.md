# Loading all 179 verifier records

[VerifierUnpack2752](../src/VerifierUnpack2752.lean) runs the existing
2,752-byte verifier from the contest loader through the final residual
check. The public input, companion images and HASH answer function are
arbitrary. The theorems are in `Alias29.U2752.Verifier.Unpack`.

| Endpoint | PC | Maximum instructions | Maximum cycles | HASH blocks |
| --- | ---: | ---: | ---: | ---: |
| Digest rejection | As in [Locate.halt](VerifierPosition2752.md) | 72 | 219 | 1 |
| Fixed loop exit | 6192 | 53,312 | 84,200 | 1 |
| Ring entry | 6496 | 61,021 | 96,016 | 1 |
| Residual rejection | 6492 | 61,024 | 96,019 | 1 |

## Joining the two loops

`stride_eq` and `dividend_eq` identify the products and dividends of
`FixedLoop` and `FixedWire` for every prefix length. `outputs` turns
the machine records into the wire records slot by slot. `invalid`
expresses parse failure using the machine dividend after field 143.

`ready` converts `FixedLoop.Done.path` and the prior `RingDigits.AtUnpack`
witness into `PathLoop.Entry` and `FixedWire.Outputs` at the same PC.
Both execution paths use that entry.

## Limits and readback

`ready` uses the [fixed loop](VerifierFixed2752.md) to establish all
[path dispatch](VerifierPathLoop2752.md) inputs for the profile chosen
by the digest. At most 19 limbs are still active. No later division
increases this number. The 36 divisions cost at most 179 instructions
and 293 cycles each. Extraction, stores and branches add 1,256 to
both totals. This gives `path_steps` and `path_price` before the
eight-instruction dispatch and final test are charged.

`advance` requires a passing digest and a successful `Wire.unpack` on
that profile. It gives a resumable execution with the exact remaining
fuel at the first ring instruction. `RingEntry` retains the original
input, image data, decoder tables and low memory from the actual
ring-digit computation. The 143 [fixed fields](VerifierWireFixed2752.md)
and the 36 path records, including their moduli, all describe that
same decoded signature.

`reject` executes the failure path if the digest passes and the path
loop leaves a nonzero residual. `rejected` combines that case with
digest failure for the official `Submission.run`. It returns no result,
uses one block and takes at most 96,019 cycles.

A successful parse reaches the ring. Signature acceptance and the
remaining execution costs still depend on the subsequent verification
stages.
