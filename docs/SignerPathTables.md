# Path moduli in the loaded signer

[SignPathTables](../src/SignPathTables.lean) checks the seven
halfword rows written by `path_table` in the
[signing generator](../generators/sign_image_2752.py) against
`Signer.image`. The namespace is `Alias29.U2752.Signer.Scan.PathData`.

| Start | Use | Halfwords in load order |
| --- | --- | --- |
| `0xffb300` | HT0 | 124, 512, 512, 128, 128, 32, 16, 16 |
| `0xffb320` | HT1 | 78, 512, 512, 256, 131, 32, 17, 16, 1 |
| `0xffb340` | HT2 | 90, 512, 512, 128, 120, 32, 32, 8 |
| `0xffb360` | HT3 | 0, 256, 128, 56, 32, 16, 16, 1 |
| `0xffb380` | 16 owners | 128, 512, 512, 256 |
| `0xffb3a0` | 32 owners | 128, 512, 512, 16, 256 |
| `0xffb3c0` | 64 owners | 128, 512, 512, 16, 16, 256 |

`bytes` selects each byte from packed data block 83. `loaded`
proves the corresponding little-endian halfword reads after the key
and message are loaded, for every signing input. `Table.transfer`
uses preservation of the containing words in
[`0xffb300`, `0xffb3d0`). `from_keeps` specializes it to the
memory frame already used for the saved tokens and high data.

`Table.top` discharges the seven positivity checks in the
[HT3 walk](SignerHT3Path.md), starting one halfword after the
special top edge. `Table.lower` discharges the checks for each
[lower path](SignerLowerPath.md), including both lengths of HT1.
The exact table includes the special zero. The HT3 positivity
result excludes that entry. Earlier execution still needs to
preserve these words through each call.

[SignOwnerTable](../src/SignOwnerTable.lean) discharges the exact
`OwnerPath.Table` premise of the [owner walk](SignerOwnerPath.md)
for all three heights from the same `Table`. It includes the final
halfword of each row, used at the last sibling before opening.
