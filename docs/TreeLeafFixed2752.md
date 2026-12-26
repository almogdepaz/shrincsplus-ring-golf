# Continuing an HT3 group under a fixed HASH function

[TreeLeafFixed2752](../src/TreeLeafFixed2752.lean) gives the fixed-function
execution form of [TreeLeafPrf2752](../src/TreeLeafPrf2752.lean).

`TreeLeaf.fixed_prefix` applies to a `SimRun` whose postcondition fixes its
entire `ExecCost` and whose step bound equals the step count. Instantiating
the continuation with zero fuel yields an unfinished execution at the exact
boundary. Evaluating both programs under the same HASH function determines
the intermediate state and ideal answer. The evaluated execution split then
resumes that state for any additional fuel with the same cycle and compression
charges. The existential state is outside the quantifier over fuel.

`TreeLeaf.run_group_fixed` specializes the result to each group index below
35. It takes the checked code at the group base, the `Ready` register
invariant, and the two seed words. It supplies `Coefficients` for the
ordered answers, `Preserved` for the link, stack and memory frame, and the
exact `groupCost` charges. The next loop must establish readiness again
before invoking the next group.

`TreeLeaf.run_fixed` also includes the initial register setup. At the
group-zero entry it takes the PC, x11 equal to zero and the seed equality
for memory words 24 and 16. The 118-step prefix costs 1801 cycles and 13
compressions.
