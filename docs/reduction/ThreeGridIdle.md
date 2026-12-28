# Idle ordinary labels and delayed opening

**Paper lower bounds at the positive replay.** Rebooking row zero alone cannot cover the original grid. Even deleting A from the three marked roles as in [the proposed Opening](ThreeGridOpening.md) leaves large terms. This concerns that pricing method with the remaining options unchanged. It does not assert that an actual physical path needs the delayed assignments.

Use only dates 19,23,27, so t=j+1 is the cut. Keep [the direct family](ThreeGridDirect.md) and also let the selected ordinary label visit at j−1 then take the target turn at j. In the latter case the miss is unchanged since the two children of this helper's parent miss the sibling and the chosen child has relative difference ±2. Replace the final rank comparison probability by that for sends only on the first two digits. Denote this ratio by R.

## Additional labels

At row i there are i further ordinary labels. Keep each idle with relative site at t outside {0,1,1025,1026}. These are precisely the residues excluded by requiring coldness, absence of visit and avoidance of both sibling children. Counting all prefixes in a consecutive interval of length n gives at least f(n)=n−4⌈n/2049⌉ allowed. Put N=w·2ᵗ, U=f(N)/N and V=U−1/(w·2⁸). Multiply the row-zero prefix L by Uⁱ. The selected label has either a centered or an active cold lane, so it is distinct from the idle labels. Multiply by choose(i+4,4) for the change in ordered label count, and by the ratio of the row weights.

Add one more rank improvement. Use an idle label matching the owner and first d turns then visiting at d, for 8≤d<t−4. Its remaining suffix has length t−d−1. Sum gain(d)·f(2^(t−d−1))/N as in the direct calculation. For this increment alone exclude matching owner and first eight turns on all other idle labels (giving i·V^(i−1) including the choice) and on the three markers. For a marker at depth h subtract at most ⌈2^(h−8)/2049⌉ prefixes from its lower count. For near apply this at t separately for each preimage. These subtractions exclude the earlier improvements, so only the incremental rank mass is added.

## Continuations

In the following subscripts write only K,A,B, setting C=D=0. The common prefix includes the centered path's original rank factor and unit factorial. Each column uses one of the following multipliers before subtracting the booking.

* Original A subset uses T₂₁₀ + 2R T₁₂₀.
* Near delayed to B uses T₂₀₁ + 2R T₁₀₂ + R T₁₁₁.
* No cold A uses T₂₀₁ + 2R T₁₀₂.

The second and third columns also apply to the proposed late image price. For a fixed original preimage and suffix the injection sends all retained near prefixes in one trace to a single new cut key, preserving the lower count. Average the preimage bounds as before. This argument needs no upper estimate of the image peak. For B keep only the term shifting B into the next A. Take no returns before 28 and then the two return cohorts from the direct calculation. With n delayed labels at 28 the second word has n fresh labels, so i survivors from the first word and k from the second leave i+n−k candidates in the second cohort.

## Allowance and summed positive excesses in μG

Run `python3 -I -B docs/reduction/scripts/three_grid_idle.py`. Columns are alternative tests. Do not add their excesses. Rows 13 through 24 give zero excess in each test. A lower bound below the allowance says nothing about closure.

| Row | Reserve + debits | Original A subset | Near delayed | No cold A |
|---|---:|---:|---:|---:|
| 0 | 7.4221021e-05 | 0.00021217892 | 0.00040675137 | 0.00010453576 |
| 1 | 0.00062484069 | 0.0041094785 | 0.0079224936 | 0.0020056775 |
| 2 | 0.0031779526 | 0.030130161 | 0.058585009 | 0.014444964 |
| 3 | 0.011786196 | 0.13016112 | 0.25653857 | 0.060530619 |
| 4 | 0.03519669 | 0.39009423 | 0.78557325 | 0.17225798 |
| 5 | 0.090114729 | 0.87706653 | 1.8288501 | 0.35290839 |
| 6 | 0.20129915 | 1.5315386 | 3.3894196 | 0.5085217 |
| 7 | 0.40456282 | 2.0865015 | 5.1346576 | 0.46138804 |
| 8 | 0.7349123 | 2.0789823 | 6.3906548 | 0.13061825 |
| 9 | 1.2126516 | 1.4157849 | 6.4009698 | 0 |
| 10 | 1.7728163 | 0.37770063 | 4.6323479 | 0 |
| 11 | 2.5828329 | 0 | 2.4300908 | 0 |
| 12 | 3.331369 | 0 | 0.10040076 | 0 |
