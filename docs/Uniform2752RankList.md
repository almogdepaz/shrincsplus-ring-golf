# Evaluating a complete 2,752-byte draw in Lean

[Uniform2752RankList](../src/Uniform2752RankList.lean) gives a list
implementation of the [rank decoder](../src/Uniform2752Unrank.lean).
The application to [Draw.decode](../src/Uniform2752Draw.lean) is
`Uniform2752.CountScreen.Draw.decodeList_eq`. For every layer and
144-bit answer, both implementations reject together or return the
same carry, index and digit function.

## Reusing counts

For a fixed suffix of widths, [Rank.ways](../src/Uniform2752RankCount.lean)
uses the coefficient at the requested sum of a packed polynomial when
the box fits in a radix cell. During a scan the sum changes many times
while the widths stay fixed. `counts` builds this packed value once.
If the box is too large, `atSum` uses the same exact count as `ways`.

The split scan prepares one value for each half. It uses the original
`seek` order and the same division by the right count. Each half then
prepares a value for the suffix of each digit. The result is a list,
so later lookups need no further calls to `seek`.

`Rank.decodeList_eq` states that this list equals `List.ofFn` of the
original decoder. It holds for every width vector, target and rank,
including the shorter first digit of the last layer. The implementation
runs in Lean and leaves the RV64 code and its execution costs unchanged.
