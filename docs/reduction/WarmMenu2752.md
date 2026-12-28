# A shared evaluator for the front and rear menus

Store the action for residual r in bits 2(r−1) and 2(r−1)+1 of
the policy word at each level. Carry the five-channel suffix
through the four rear slots, latest date first.
A state holds a function of s. Action one calls this function on
the current and preceding channels. Action two does the same in
each Horner step. Channel zero has no predecessor. Slots in front
have c=d=0, so they depend only on their own channel. Only rear
slots use the smaller pad on constant terms. The suffix starts at
one in channel zero and zero elsewhere.

All menu levels are even. A pass taking every second residual
therefore works for both families. If cap C is positive, offset
zero of a completed list is residual C and offset i is C−2i.
For an empty list use zero at positive residuals and the supplied
suffix otherwise. At a level of value v the current residual r
uses index v/2−1 of its tail in the single push case. In the
repeated case use index (C−r+mv)/2 of the completed list for the
lower levels. Stop at m=min(D,ceil(r/v)) for degree limit D.
Each contribution has at least m pushes, so this cut preserves
every needed term.

For the selected case the 896 and 1024 bit widths follow from
[the uniform bounds](WarmMenuBound2752.md). A slot uses radix
2^bits and index n(D+1)+h. The term at stage j in the Horner
sum is trimmed through degree D−j before applying its factorial
weight. A push trims through D−1 before raising the degree.
Take the maximum of front candidates after extraction.
The comparisons use the four [source](WarmSource2752.md)
tables, covering 692 digits in 72 words. The calculation takes
the menu fee fields, caps and policy as input. It derives all
edges without a list of states.
