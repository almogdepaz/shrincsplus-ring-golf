# From guarded fees to direct summation

The [ledger component](WarmLedger2752.md) distributes the
two multipliers and evaluates direct sums. The reindexing
lemma concerns any data of this shape. At fixed p write the
guarded fee in r,a,h order, with r and a traversing 0,…,p and
h traversing 0,…,a. Multiply by the price at y and sum over
0,…,4+p. Move y inside and exchange r with a and then h.
The h limit depends only on a. No range moved across a
dependent binder.

For fixed a,h drop the r>h terms, which have false guard.
Then set k=h−r and e=4+p−a+r. The allowed y form exactly
the interval k,…,k+e since k+e=4+p−a+h≤4+p. Remove the
zero suffix, translate past the k zero terms and put i=y−k.
The sum over i from 0 to e now agrees term for term with the
uncompressed direct sum. The proof uses natural subtraction
only on guarded indices. There is no truncation error at the
two edges. This gives a row comparison in the original
guarded fee order with the two price factors still separated.
