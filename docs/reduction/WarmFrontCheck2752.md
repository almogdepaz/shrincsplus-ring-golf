# Checking the front words at load 28

For the [source probe](WarmSource2752.md) retain degree n≤15
and flagged count h≤n. Pack at index 16n+h with 896-bit slots.
A push multiplies by max(a,pad·b)+bY and shifts one degree.
Truncate the input before each push. This keeps h≤15 even
temporarily. Addition and scalar multiplication commute with
discarding degrees above 15. A bound on each coefficient
comes from running the same nonnegative circuit at Y=1, retaining
the degree truncation. The generator checks that bound at each
state. The two pads are 170 and 194.

The policy, caps, fee fields and edges of the recursion are
generator inputs. Emit one ordinary definition per reachable
nonterminal state, in dependency order. For action one, add
the pushed children weighted by the upward-rounded fraction
min(v,r)/r in units of 2^32. For action two, apply Horner's
rule to the children weighted by ceil(2^(32m)/m!). Omit m>15
as even the constant term will then be pushed out of range.
The untrimmed graph has 1234 states including terminal choices.
The generator compares the packed result with the original
dictionary recursion. The Lean check covers evaluation of the
emitted circuit, from its supplied edges and fee data through
the final precision change. It does not establish the policy
or verify the graph traversal.

For the near and far roots add one extra push with fields
(1024,2) and scale 2^32 to the far component before addition.
Use d=0 for low and the coefficientwise maximum over d=0,…,3
for high. Raise by 42(28−n) bits, round up by 1073 bits and
compare the 16 rows for each pad.
