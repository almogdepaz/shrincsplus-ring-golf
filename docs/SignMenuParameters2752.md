# Degree bytes from decode to owner search

[SignMenuDigits2752](../src/SignMenuDigits2752.lean) checks that the
510 bytes at `0xffc000` in the loaded signer are the 255 halfwords
of the top alphabet. The field decoder chooses one by reducing its
first quotient modulo 255. The first two nibbles become separate bytes
at 5120 and 5121. Both lie in the range 0 through 7. The proof checks
the shared destination of the first two stores, all later decoder
stores and profile selection. `Menu.Degrees.from_loaded` applies to
the 310 ordinary instructions from `0x13c0` to `0x1b48`, assuming x2
is the state base and the words at and above `0xff6000` have survived.
The two token words below that range can change during startup.

## Two uses of the bytes

[SignRingToMenu](../src/SignRingToMenu.lean) now exposes
`RingRows.to_menu_frame` alongside `to_menu`. It retains the decoded
words in [4192, 5184) and all 46 metadata records. Byte six of record
`i` holds the digit loaded from `5120 + i`. Byte five holds a separate
cap loaded from `0xfffd38 + i`. The ordinary rows use the caps for their
compression counts. The menu loads its two degrees from the original
digit addresses.

[SignMenuParameters2752](../src/SignMenuParameters2752.lean) combines
the degrees, the [menu table](SignMenuRun2752.md) and the ring caps
in `Stores.Menu.Parameters`. The prefix theorem
`Live.menu_parameters` produces these at the attached-tree entry
for a selected, paying visit with the image data intact.
The continuation must preserve that data and the word at 5120
until the ring entry. `Parameters.keep` transfers all three facts.

From `0x69cc`, `Menu.to_seek` and `Menu.seek_piece` assume the state
base, one of the three height words and these parameters. They run
the ring, the menu clear and the corresponding tree setup through
the first seek. `AtSeek` retains the parameters, the decoded fields,
all metadata, the retry data and history, the saved state except the
cleared pad word, and 128 cleared flags for each active owner.
`AtSeek.menu_digit` reads the first two digits back from the metadata
and equates them to the values used by a menu call.

## Repeated calls

`Parameters.priced` discharges the table and degree premises for a
valid menu call. `Parameters.returned` restores the same facts on
return. `Returned.low`, `Returned.retry` and `Returned.history` expose
the corresponding memory guarantees. `Clear.price` gives the allowance
of 49 for a still-cleared owner. `Clear.other` preserves another
owner's flags across that call. The caller still supplies the port
registers, owner, destination and index bounds at each menu entry.

## Startup and retries

[SignMenuPayload2752](../src/SignMenuPayload2752.lean) records the
surviving image words as the stable projection `Menu.payloadMemory`.
`Counted.menu_first` establishes it at the first live scan using
the high-memory frame across narrowing, the seed call and resume.
`Counted.first_with_payload` lets callers combine it with the data
they retain from the computed rows.

At an accepted visit `Live.menu_attached` takes the preserved words
from that projection. On failure `Live.failed_payload` uses the
existing retry-word and bitmap guarantees to carry the projection
to the next admission. `Live.failed_with_payload` applies when a
caller also has another stable projection. Its preservation premise
for the failed visit only adds the words of that other projection,
since every image word already belongs to `RetryWord`.
