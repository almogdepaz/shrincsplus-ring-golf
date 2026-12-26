# Lookup table in the loaded 2,752-byte signer

[SignLookupTable](../src/SignLookupTable.lean) proves
`Alias29.U2752.Signer.Scan.initial_table` for every key and message.
It supplies the `Hot.Table` premise of
[`TargetReady`](../src/SignGateTarget.lean) at the initial state of
`images2752`.

* `initial_data` establishes the entire 40,960-byte payload at
  `0xff6000`. The loader writes both 32-byte inputs below the payload,
  at offsets 0 and 48.
* `lut_prefix` checks the first 21,060 bytes of
  [the signer image](../src/SignImage2752.lean) against
  [`Alias29.Images.lut`](../src/Alias29Images.lean). Lean checks 82
  complete blocks of 64 words and the first 17 words of block 82,
  extracting the bytes in little-endian order. The proof reuses the
  image literals directly.
* [`Hot.table_load`](../src/Alias29HotData.lean) turns this byte
  equality into 5,265 machine reads. For each `i < 5265`, the 32-bit
  word at `0xff6000 + 4*i` has value `128*(i%39) + 79872*(i/39)`.

`initial_table_of_frame` transfers the result to a later state given
unchanged memory at the 8-byte aligned addresses in
`[0xff6000, 0xff6000 + 21060)`. This includes the doubleword containing
the final entry. A startup execution must still establish that memory
condition, the scan registers and the two saved tokens.

Check with `python3 -B tools/build.py SignLookupTable` in the project's
Lean environment.
