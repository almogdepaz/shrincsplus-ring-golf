# From a checked schedule to an exact coefficient

WarmPass2752.early and WarmPass2752.late specialize the
[quadrant interface](WarmRouting2752.md) at the selected
slot and distance pairs. They take an arbitrary policy function,
padding from 12 through 194, either fresh flag, a residual at most
512 and an encoded schedule. Their computational hypothesis is
that covered returns true. This checks schedule validity and
coverage of the supplied root. The conclusion identifies a
digit of the returned word with the corresponding raw row entry.
It leaves policy identification, input caps and composition to
the caller.

The front uses one row and D+1 columns. Its last column is zero
before a push because the entering degree is below D. Its marked
coefficients vanish by the fee check. The rear uses a square
of side D/2+2 with a final guard on both axes. For an original
coordinate above D/2 take the flipped orientation. This choice
can be made independently for each axis.

For each push WarmAxis2752 interchanges zero and one increments
on a reflected axis. WarmClip2752 proves that discarded entries
cannot return to the retained rectangle. WarmRect2752 expands
the rectangle in two successive radix encodings and proves the
shift identity at a zero edge. WarmPush2752 then applies the
identity to the four terms. WarmPacked2752 isolates the degree
zero plane by shifting the whole word and corrects its padding
by subtracting a nonnegative difference only in fresh mode.

WarmRep2752 represents an intermediate by rows that agree after
clipping and are bounded pointwise by the full oriented rows.
This relation survives addition and scalar multiplication.
Only the final sum at a mask needs the [digit bound](WarmBound2752.md).
WarmMask2752 splits AND at a power of two and applies the
identity through digits and planes. WarmChoice2752 and
WarmHorner2752 use this result via MaskLaw. WarmJoin2752 then
instantiates the action recurrence for each suffix of a menu.
The degree-zero final Horner stage has a zero push input. At
a shorter stage cut off by the residual, every remaining
coefficient is zero by the ceiling test in the raw recurrence.

These proofs apply to the scalar packed kernel defined in
WarmPacked2752. They do not measure the timing of its use in
a complete bank.
