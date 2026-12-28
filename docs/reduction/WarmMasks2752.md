# Checking the full last book at 2,752

Extend the [full-mask calculation](WarmBook2752.md) to all
16 masks. Keep load 28, count 13, first mask 1 and s=4.
The last-book coefficients are common to all these entries.
There are 1956 distinct rows across 16 histograms. The
315-word support with multiplicities is the flattening of the
[alphabet groups](WarmDualInput2752.md). Use its already
checked cumulative table.

For a target w, let F(m) be the count of words strictly below
w in each coordinate selected by m. Replace every unselected
threshold by eight. The packed table reads F(m) in one digit.
For each mask m the first form has linear term F(m) and
constant term the sum over absent i of 2^(3−i) times the
count for the selected coordinates before i. The two other
forms sum entrants from dates zero and two respectively.
At date i include 16 times the count for bit i, an extra
16 times the whole mass when i is absent, and for each later
absent j add 2^(4+i−j) times the count for selected dates
strictly between i and j. The carry is 2^(1+i) times the count
for dates strictly after i. These are the rank and entrant
formulas of TraceGenerate at width 16, band 8, phase 1.
Use ordinary literals for the packed bins and support indices.

Map each support point to its supplied row index and check
its six fields exactly. Add the multiplicity in the indicated
11-bit frequency slot. The total is 2025, so this cannot
carry. Compare the result with the entire frequency word.
Every nonzero frequency then has a contributing support point.
Python compares the histograms with the projected-word
procedure of WorkerThreeMenuRank. The book preserves first
occurrence order for the original last alphabet.

For j=0,…,9, b=0,…,15 and h=0,…,b compute the signed subset
sums independently for each coefficient. The 560-bit digit
bound follows from 2025·(256·2025)^24 < 2^560, since j+b≤24.
Each price is rounded with [the same 35-bit encoding](WarmBook2752.md).
There are 1360 words and 2782692 hexadecimal literal characters.
The full predicate WarmCore.last checks each mask's coverage.
