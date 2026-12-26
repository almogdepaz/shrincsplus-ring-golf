# HT3 batch search and first internal result

The `Alias29.U2752.TopBatch` lemmas compose
[the batch entry and filter](TopBatch2752.md) with
[ordered child combination](TopCombine2752.md). Pass `keygen_batch`
or `signer_batch` as the image witness. The tree entry b is `0x1148`
for key generation and `0x5808` for signing. All costs count both
instructions and cycles.

## Root

[TopBatchSearch2752](../src/TopBatchSearch2752.lean) proves
`combine_root` from combine. The frame pointer equals the root pointer.
`Children` gives the frame span, adjacent child frames and two lists of
m and n readable pointers. The pure `prepared` view takes the cursor
and limits from those frames in the incoming memory.

If no labels agree, the root reaches miss in (8n + 6)m + 6 cycles.
Otherwise it reaches offer with x7 equal to two. The first matching
indices i and j give the left and right records in x17 and x18 and
the cost is 5 + `pairCost n i j`. The theorem preserves memory in
both cases.

## Nonroot

[TopBatchCombined2752](../src/TopBatchCombined2752.lean) proves
`finish_internal` from full with nonzero x7. The input frame has a
nonzero LEFT field. Its r old slots lie between START and END. The
output starts empty, with space to write one pointer. Frame, slots and
output are aligned and ordered. The caller supplies the child ranges
in the pure memory view `completed s f`, which writes END into COMPLETE.
No intermediate machine execution is required as an input.

[TopBatchInternal2752](../src/TopBatchInternal2752.lean) derives the
lookup registers from the actual entry instructions. `InternalExit`
distinguishes four outcomes.

| Case | Exit and result |
|---|---|
| `exhausted` | No equal labels. Filter the empty output and move to the previous frame. |
| `issue` | No old slot matches the first equal pair. Reach matched with x17 and x18 and mode two. |
| `resume` | Reuse the first old match and reach right_out with the right cursor advanced. |
| `filled` | Reuse the first old match and filter the single output when the new cursor reaches or passes STOP. |

The costs in `InternalExit` include every branch taken. All four cases
fit (8n + 6)m + 7r + 36 cycles. On either filtered exit, x4 moves back
64 bytes. The next PC is combine for the root and seek otherwise.
[TopBatchOutput2752](../src/TopBatchOutput2752.lean) proves the single
pointer survives exactly when the old record's original TWIN is zero.
It also gives the new USED, the retained output, and preservation of
aligned words outside COMPLETE, USED and the single output entry.

This is a first-result theorem. It leaves continuing from matched or
right_out, establishing the input ranges across visits, and bounding
the number of visits to the outer tree proof.
