# Evaluating the four rear menus with the suffix in place

The [source probe](WarmSource2752.md) needs only s=4, n≤19.
Keep five channels s=0,…,4 and pack each at digit 20n+h
of radix 2^1024. Channels and degrees never decrease during
a push. Drop the degree-19 terms just before pushing, so the
flagged count stays below 20. Check the digit bound on each
state by summing over h separately at each (n,s).

Start with the constant one and process slots 11, 10, 9, 8.
At a successful leaf of a slot use the entire previous suffix
as the value. A failure gives zero. Each push uses pad 12 on
the degree-zero part and the ordinary pad on positive degrees.
For one suffix monomial of degree zero this is precisely the
fresh recursion, since the first push raises the degree. For
a positive degree monomial all pushes use the ordinary pad
and commute with multiplication by that monomial. Linearity
in the suffix now gives the sum of the two dictionary products.
This argument also permits Horner evaluation of repeated
pushes with factorial weights. More than 19 pushes give zero.

Use the same policy and fee inputs as the Python recursion,
with ordinary pads 104 and 194. Each output word consists of
the s=4 coefficients raised by 42(28−n) bits, rounded upward
by 1105 bits, and placed 176 bits apart. Compare all 20 words
per pad, covering 420 entries including zero positions. As for
the [front](WarmFrontCheck2752.md), the Lean check takes the
generated dependency graph as given. The Python check compares
with the separate fresh and ordinary dictionary evaluation.
