# One invoice per residual at 2,752

WarmCaps2752 takes the packed cap word as a parameter. For the
loads 3 through 28 the intended argument is Ordinary2754.cap q
from Uniform2754OrdinaryGapLimits. Its last case uses the word
in Alias29WaveNumbers. The window recurrence reads the low
twelve bits of each sixteen-bit field. The start formula uses
width 512 or 256. The other slots use the invoice at date
slot + 25. Natural subtraction handles nonpositive residuals.

The [guide check](scripts/warm_caps_2752.py) covers 3,432 starts
and 3,003 invoice prefixes. Every prefix minimum equals the
invoice at the last count. This holds independently of the
input word by WarmCaps2752.last.

Indeed, for count i the charge subtracted after the constant
residual is q·a + i·(m−a) with truncated subtraction, where a
is the loss at i and m is fixed. The loss never decreases as
i increases. For i ≤ n ≤ q write b for the loss at n. Then

    i·(m−a) ≤ i·(b−a) + i·(m−b)
             ≤ q·(b−a) + n·(m−b).

Adding q·a gives the claim. This argument covers the two losses
that change after counts 5 and 10 without splitting the invoice
scan into regions. Counts above q are outside the claim.
