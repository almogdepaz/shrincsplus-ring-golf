# Retrying a paid visit after an owner miss

This continues the [first owner visit](SignMenuRoute2752.md) in the 2,752-byte signer.

[SignOwnerRetry](../src/SignOwnerRetry.lean) takes the saved data from
`Search` or `First` plus the memory frame supplied by the owner walk.
The frame needs x2, the paid counter, the next index when a paid slot
remains, the retry words, history bitmaps and the caller's extra words.
If the walk ends before the link is restored, the caller also supplies
preservation of x3 and the saved link. `Search.control` and
`First.control` establish their input values, including the link after
the first menu call.

The entry point determines how many ordinary instructions remain before
the retry join at `0x1450`.

| Entry | Required status | Instructions |
| --- | --- | ---: |
| Owner miss instruction | Any | 7 |
| Link reload | x10 = 0 | 6 |
| Caller result test | x10 = 0 | 4 |

`Saved.owner_failed` performs this suffix and the retry logic without
another HASH. Despite the shared retry address with HT0, the history
gains `(p,.owner)` and both bitmaps stay unchanged. The retry tape
records the current digest. Exhaustion can close the execution.
`Saved.owner_result` handles all three return tags. The stop tag
rejects, and the selected tag uses a caller-supplied continuation from
the same result test.
