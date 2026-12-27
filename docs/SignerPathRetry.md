# Path padding through a paid retry

[SignPadsRetry](../src/SignPadsRetry.lean) extends the
[first paid visit](SignerPathStartup.md) at its failure site. All
theorems are in `Alias29.U2752.Signer.Scan.PathWire`.

## Where the proof starts

The live scan that issued the failed query supplies the
[visit data](SignVisitData.md) and `ZeroPads`. The failed body must
supply `Failure n k p f old t` at the relevant handler. This includes
its PC and bitmap arguments, the saved base, the PAID counter, the
advanced index if another paid slot remains, and equality to the live
state on retry words, bitmaps, `VisitData.region` and the 36 padding
words. Here `n` and `k` count the remaining salts and paid slots.

## Executed instructions

`failed_steps` starts at `t` and runs to the next live scan or to the
rejection branch at `0x136c`. All instructions cost one cycle each.

| Failed stage | Entry PC | Steps to 0x1450 | Bitmap action |
| --- | --- | ---: | --- |
| Third | 0x142c | 4 | Mark the third coordinate |
| Second | 0x143c | 5 | Set the bit for the second coordinate |
| First or owner | 0x1450 | 0 | Keep both tables |

The slot test takes three more steps when `k = 0`. Otherwise the
test, reload, packet stores and salt test together take 32 steps.
The bitmap stores avoid the padding region. The resume stores are
confined to the 64-byte packet at `0x1000`.

The result includes `SamePads old v` and `ZeroPads v` for both
outcomes. A continuing retry also has the padded live invariant,
with the failed place and stage added to the history and the issued
answer recorded in the tape. `failed` provides the corresponding
`FixedSegment` with zero additional HASH blocks.

## Exit or next admission

If either counter is exhausted, `failed_halt` includes the three
final instructions and gives the interpreter's failure result with
zero padding. Otherwise `retry_admitted` composes the retry with
`r` skipped salts and one further admission, conditional on the
digest decisions for the updated history. The path from the failure
site to `0x1b48` uses exactly `r+1` HASH blocks and at most
`writeSteps f + 32 + 378*(r+1) + 424` cycles.

The proof leaves the execution from the preceding admission to its
failure site, including padding preservation by that body, to the
caller. It does not establish that a further salt is admitted.
