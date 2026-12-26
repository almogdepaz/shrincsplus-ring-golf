# Owner offer and miss execution

`SignOwnerOfferRun` places the three owner offers into `RingRows.Run`
for composition with surrounding signer execution. At each height,
`OwnerOffer.Callback.issued` takes the offer PC, control register, saved
return link, state pointer, positive offer count, valid pair and HT0 count
table. It executes the save and packet instructions, checks the concrete
one-block ECALL, and uses that query’s answer in the gate, decode, screen
and restore paths. The resulting `Done` is relative to the original
offer state and the fixed HASH answer function.

`unpaid` starts at the same offer PC with an empty counter. `missed`
starts directly at the miss label. Both return zero to the saved link
without any query and preserve the state pointer, register snapshot and
memory. The caller must supply the entry conditions for each exit.

`issued_bounded` gives the evaluated execution and the composable run
for the same endpoint. Including the save, packet and restore, the bounds
are 267 cycles for a gate miss and 12,394 cycles overall. A drawn answer
also gets a bound expressed in its actual selected sum.
