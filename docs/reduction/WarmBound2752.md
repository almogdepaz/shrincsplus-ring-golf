# From growth budgets to packed digits at 2,752

[Growth](WarmGrowth2752.md) applies to every square of coefficients
with indices from zero through N, for arbitrary N. In WarmTotal2752
a shift by one inserts a zero and drops the last entry of a line.
Consequently shifting either coordinate cannot increase the sum.
Expanding a push into four shifted copies bounds the new sum by
the old sum times the level cost, including when the first push
uses 12 in place of a padding parameter at most 194.

WarmBound2752 applies the integer inequalities to those sums.
For a single action, each residual has the same degree budget.
Associate each alternative with its cost and its weighted sum.
The sum of costs is at most B. The same argument works on any
sublist meeting that bound. For a repeated action the inner
induction decreases the remaining degree while increasing the
stage. The base case has no push term. Rounding a price up
preserves its upper bound P, and rounding a factorial weight up
preserves its upper bound P^j.

The head induction accepts any suffix satisfying FamilyBound.
For the empty suffix the unit costs 1024 in budget units.
Budgets records both inequalities for each head and the sum
condition for the single action. Given such a certificate and
k below 16384, choose N = s+i to bound an individual entry by
the square sum. The resulting strict inequality supplies the
Bounded argument of WarmSheet2752.materialize. This implication
does not require a choice of policy or a particular cap.
