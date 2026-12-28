# Checking the two price words at load 28

Use the [selected component](WarmSource2752.md) with v=15. The only
subset is the full one and its first rank form is zero. Only j=0
survives. Start from the 303 weighted pairs of affine forms for
this subset and six rows of positive moment differences. The probe
takes these as inputs. It does not certify their upstream generation.

For b from 0 through 15 evaluate every product of b forms with h
choices of the second form, for h from 0 through b. The radix
2^560 suffices since the coefficient sum is at most
2025·(256·2025)^b. Divide each digit times 2^500 by
2025·(16·2025·4096)^b rounding up, then round up again with
shift max(0, bit length minus 25). Take the sum or maximum over h
before folding columns 6 and above into column 6. Check both
seven-digit literals against this calculation. Even the sum of
all rounded entries is below 2^576 by the coefficient bound.

For p from 0 through 15 contract each quote with both payout
polynomials. For n choices of which m are special the polynomial
is (1+4X)^m (1+2X)^(n−m). Its value at one plus one gives a safe
radix. Multiply the reversed moment row for c by
(2048+8Y)^(24−p−c), taking coefficient 28−y. Include the point
mass in channel 6. Scale by 2^(11·(28+c)), the falling factorial
13·12·11·10 and p!, then round the sum upward by 4077 bits.
The generator bounds all intermediate nonnegative coefficients
by evaluation at one. This allows a single multiplication per
channel with radix 2^4608. Check the resulting 176-bit slots
against both packed price words for all p. The two checks cover
136 histogram products and 400 output digits.
