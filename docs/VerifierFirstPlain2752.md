# Loaded verifier through the plain HT0 chains

[FirstPlain.all_inputs](../src/VerifierFirstPlain2752.lean) covers
the loaded 2,752-byte image through PC 9212 under any fixed HASH
function. It includes both early [loader failures](VerifierLoadedPath2752.md)
and all three layer failures. Only a successful input reaches the
continuation at the first pair writer. The namespace is
`Alias29.U2752.Verifier.FirstPlain`.

## Actual HT0 input and outputs

[entry](../src/VerifierPlainLoader.lean) uses the ordered owner labels
and the digest address words preserved at PC 8188. It derives the
[draw entry](VerifierDraw2752.md) including both control and rank
tables. The low 144 bits of the answer to `DrawEntry.request` determine
the [decode](VerifierLayerRank2752.md), carry and digits.

* `from_loader` assumes a passing digest, successful selected-profile
  unpack and `Pass` for the resulting draw. This last condition means
  a successful decode, an in-range sibling reconstructed from field
  140 and the carry, and coverage by the final nine digits.
* [Done.bank](../src/VerifierPlainResult.lean) gives the twelve
  129-bit endpoints of [the plain chains](VerifierPlain2752.md) using
  signature marks 46 through 57. The expected endpoints depend only
  on the HASH function, digest, signature, layer and decoded digits.
  The proof identifies both stored limbs and the corresponding bit
  in x24 for each endpoint.
* [Frame](../src/VerifierPlainFrame.lean) preserves the two record
  tables and inputs even at a layer rejection. At PC 9212 the saved
  HT0 path cursor is at 4400, the sibling limbs at 4416 and 4424 and
  the decoded words at 16384. The address words, route, rows, rank
  bank and image data survive.

## Exits and exact charges

[Reject](../src/VerifierPlainCosts.lean) describes the first failed
test. [reject](../src/VerifierPlainReject.lean) runs to the actual
failure ECALL with x10 equal to one. Each failure costs one block
from PC 8188. The instruction and charged cycle counts include HALT.

| Test | HALT PC | Instructions from 8188 | Charged cycles from 8188 |
|---|---:|---|---|
| Draw cutoff | 8416 | draw instructions + 3 | draw cycles + 3 |
| Sibling range | 8792 | rank instructions + 21 | rank cycles + 33 |
| Coverage | 8916 | rank instructions + 145 | rank cycles + 184 |

Here the rank costs include the draw and split decoder.
`reject_from_loader` adds the exact loader and owner charges.
For a successful layer with `m` plain digits summing to `n`,
`advance` takes `rankInstructions + 142 + 4 + 51*m + 19*n`
instructions and `rankCycles + 181 + 4 + 51*m + 151*n` cycles,
including `1+n` blocks. The equations allow any remaining fuel.

[bind and with_remaining](../src/VerifierPlainContinuation.lean)
apply to all four layers. `Pass.total` proves that `n` and the nine
remaining digit values sum to `newV`. The continuation can therefore
use the remaining calls without charging the plain prefix again.

## Standalone upper bounds

For HT0, `m = 12` and `n ≤ 435`. These bounds run from PC 4096 to
PC 9212 or an earlier exit, with 130 cycles per block.

| Profile | Instructions | Ordinary cycles | Blocks | Charged cycles |
|---|---:|---:|---:|---:|
| 0 | 99,937 | 136,713 | 985 | 264,763 |
| 1 | 99,999 | 136,786 | 986 | 264,966 |
| 2 | 99,999 | 136,786 | 986 | 264,966 |
| 3 | 100,061 | 136,859 | 987 | 265,169 |

Pair writing, the remaining nine chains and all later verifier
stages are outside this prefix.
