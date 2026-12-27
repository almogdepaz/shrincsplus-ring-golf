import VerifierDrawSegment

/-! Continue either lower path exit through the next draw. A successful
segment reaches the split decoder with the path cursor saved. A rejected
draw halts inside the segment, without consuming its continuation. -/
namespace Alias29.U2752.Verifier.DrawEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Accepted)
open Uniform2752.CountScreen.Draw (read decode)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
open Parent (Drawn Ready budget finalCost)

variable {s : MachineState} {a : Accepted} {k : Fin 4} {sig : Wire.Sig2752 k}
  {i j : Fin 36} {n : Nat}

theorem append (data : Data s a) (l : Fin 4) {b o : Nat}
    (front : Segment image (Drawn s sig i n j l.val) s b o) :
    Segment image (AtDecoder s sig i n j a l) s (b+1) (o+69) :=
  front.bind fun _ out => segment data out

theorem owner (data : Data s a) (r : Ready s sig i (n+1)) (pc : s.pc = 7464)
    (slot : j.val = i.val + (n+1)) :
    Segment image (AtDecoder s sig i (n+1) j a 0) s (n+1+1)
      (budget k i (s.getReg .x22) (n+1) + (finalCost k j (s.getReg .x22) (n+1) + 3) + 69) :=
  append data 0 (r.owner_draw pc slot)

theorem nextLayer (data : Data s a) (r : Ready s sig i (n+1)) (pc : s.pc = 11264)
    (slot : j.val = i.val + (n+1)) (l : Fin 3) (layer : (s.getReg .x23).toNat = l.val)
    (control : s.getReg .x4 = Order.row l.val) :
    Segment image (AtDecoder s sig i (n+1) j a l.succ) s (n+1+1)
      (budget k i (s.getReg .x22) (n+1) +
        (2 + (finalCost k j (s.getReg .x22) (n+1) + 4)) + 69) :=
  append data l.succ (r.next_draw pc slot l layer control)

#print axioms append
#print axioms owner
#print axioms nextLayer
end Alias29.U2752.Verifier.DrawEntry
