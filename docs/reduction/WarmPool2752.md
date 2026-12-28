# Rear ceilings for all sixteen masks of the selected row

Use the same load 28, count 13 and s=4 as in
[the full-mask calculation](WarmMenu2752.md). At s=4 the
pooled branch of AnyGenerated.rearKey applies to both flags.
The 14 ordinary masks use n=0 and key (0,cardinality).
For the two isolated masks 4 and 8 the live count j+b gives
bucket n equal to itself through five, ten through ten and
eleven afterwards. For the eight possible n in increasing
order, write t for the zero-based index. The key is
(1,popcount(t)+[v=8]) by MenuDP.special in
Uniform2754ChainRimWarmMasks. Hypothetical n=6,…,9 have
first coordinate above one so they do not affect these
suprema. Flatten the pair by multiplying its first coordinate
by five and adding its second. This gives ten classes covering
30 candidates.

The [generator](scripts/warm_pool_2752.py) uses independent
fresh and ordinary factors and [suffix composition](WarmMenuShare2752.md).
Take the maximum separately at every degree and flagged
count, including zero entries. A single mask does not always
attain the whole output row. For example in high class 2
masks 12 and 10 both supply strict improvements over the
other. The Lean test uses the suffix recursion in place of
multiplying the precomputed factors. Each candidate must
lie below the packed bound. A three-bit index at every digit
selects a candidate required to attain it. The separate
range test checks that the indices are in the class.

For the low flag the degree extent is 12, since e>12 always
uses the high flag. For high use 19. The raw 640-bit and
1024-bit digit bounds follow from [the menu bound](WarmMenuBound2752.md).
At degree e=4,…,D and flagged count i=0,…,e use index
e(e+1)/2+i−10. These consecutive triangles have 81 and
200 entries. A single row per class and flag therefore
suffices, 2810 entries overall. Raise by 42(28−e) bits only
after the maximum.
