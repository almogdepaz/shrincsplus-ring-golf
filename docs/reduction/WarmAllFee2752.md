# Exact fee words for the ten rear classes

For q=28,k=13,m=1,s=4 the early field does not depend on v.
Retain the two [front evaluations](WarmMenu2752.md) before
precision reduction, already raised. A front digit at a≤15
needs at most 51a+4+42(28−a)≤1315 bits, so use 1344.
For every [rear class](WarmPool2752.md) keep 200 unscaled
fee entries at p≤15, y≤4+p. This removes the dependence
of the fee computation on j and b until the key lookup.

The Python calculation traverses a,h,r,i once, adding at
y=h−r+i. The kernel fixes y first and calls the guarded
oneFee expression with i=y−(h−r). The r range can end
at h since the other terms vanish. The three other bounds
are a≤p, h≤a and i≤4+p−a+r. Each retained entry is checked
directly against its extracted digit. The scale p!·2048^(24−p)
is applied during the later price contraction.

At e≤19 a raised rear entry is below 2^1389 by the same
[menu bound](WarmMenuBound2752.md). The multiplier sum
for fixed p,y is below 2^101 by [Warm round](WarmRound2752.md).
Thus 3072 bits per digit suffice with room to spare. The
check does not rely on this estimate because it compares
each entry before packing to the corresponding extracted
digit. Use only the s=4 rows.
