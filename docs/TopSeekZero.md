# Returning the first child at STEP zero

[TopSeek.Shared.zero_draw](../src/TopSeekZero.lean) covers the common
return path of the top, middle and owner search loops. It starts at
instruction 18 with mode zero. The current frame names the returning
child. Its parent pointer is readable and the parent's STEP is zero.
The caller supplies valid spans for the child, its sibling, the parent
and the drawn record at the child's START.

The six resume instructions fetch the parent, reload STEP and set the
cursor to the sibling's START. The nine range instructions read the
child's first record address and set the partner limit. With STEP zero,
the limit equals the cursor regardless of the sibling list address.
The next instruction reads the drawn label. Exhaustion, STEP and CUR
stores and the return to seek take five more instructions. No partner
record is read.

The 21 instructions cost 21 cycles and make no HASH calls. The machine
returns to the seek entry with x4 pointing at the parent, mode zero,
STEP one and CUR zero. Only the parent's STEP/CUR doubleword can change
in memory. Registers outside the search scratch set are preserved.

Establishing the entry fields from a specific loader or insertion is a
separate obligation.
