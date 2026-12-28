# One menu policy for both prices

The [generator](scripts/warm_policy_2752.py) reconstructs the
planes and words from Uniform2754WorkerThreeMenuGuide.py. Run it
with Python in isolated mode to compare the generated Lean text,
or add --emit to write WarmPolicyData2752.lean. The check expands
all 26 loads in transcript order, slot by slot, descending by fee
level and then increasing by residual. It compares 1,091,584
actions with policy_bytes.

Use ten bits at position 10j of a plane for the word index,
where j is the integer binary logarithm of v+2 or v+4 in the
last two slots. Index zero selects the all-stop word. The
dictionary has 747 entries. Each word has 512 two-bit actions.
Group adjacent pairs into 256 hexadecimal digits and store
each run by its starting index and one digit. The low twelve
bits encode the last run. Working down from the upper boundary
256, decode [lo,hi) by placing the digit times

    (16^(hi−lo) − 1) / 15

at offset 4·lo. A leading zero run can be omitted. The generated
Lean source uses 34,059 bytes including the decoder.

WarmPolicy2752.checked tests the actual decoded dictionary in
the kernel. It checks the width and excludes 11 in every pair
by intersecting the word, its one-bit shift and the even-bit
mask. WarmPolicy2752.action proves that the two tests used by
the packed evaluator agree with action numbers 1 and 2. The
selection is a common input. No assertion of optimality or
price follows from it.
