import Alias29StartBase
import Alias29TreePackets
import SignImage2752
import PaidSignPaths

/-! The 2752 signer owner's chain. The first query takes two records,
then the seven unary queries walk serials 6 down to 0. The selected
degree and the final output each occupy three doublewords. -/

namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

abbrev w (n : Nat) := BitVec.ofNat 64 n

structure Triple where
  lo : Word
  mid : Word
  hi : Word

def zero : Triple := ⟨0,0,0⟩

def load (s : MachineState) (p : Word) : Triple :=
  ⟨s.getMem p, s.getMem (p+8), s.getMem (p+16)⟩

def packet (hdr serial : Word) (x y : Triple) : Nat → Word
  | 0 => hdr
  | 1 => serial
  | 2 => 0
  | 3 => y.lo <<< (62 : Nat)
  | 4 => (y.lo >>> (2 : Nat)) ||| (y.mid <<< (62 : Nat))
  | 5 => (y.mid >>> (2 : Nat)) ||| (y.hi <<< (62 : Nat)) ||| (x.lo <<< (63 : Nat))
  | 6 => (x.lo >>> (1 : Nat)) ||| (x.mid <<< (63 : Nat))
  | _ => (x.mid >>> (1 : Nat)) ||| (x.hi <<< (63 : Nat))

def query (hdr serial : Word) (x y : Triple) := mkQuery 1 le_rfl (packet hdr serial x y)

def unpack (a : BitVec 256) : Triple :=
  let r := w ((a.extractLsb' 128 64).toNat % 131)
  ⟨a.extractLsb' 0 64, ((a.extractLsb' 64 64 <<< (7 : Nat)) >>> (7 : Nat)) |||
    (r <<< (57 : Nat)), r >>> (7 : Nat)⟩

def absorb (q : Hash) (hdr serial : Word) (x y : Triple) := unpack (q (query hdr serial x y))

def serial (base n : Nat) := w (base+256*n)

def pairTag (base nonce : Nat) := w (base+1792+nonce*2^32)

/-- The first projection is the final endpoint. The second is the
node at degree d whenever that degree is reached. -/
def walk (q : Hash) (hdr : Word) (base d : Nat) : Nat → Triple → Triple × Triple
  | 0, x => (x,x)
  | n+1, x =>
    let y := absorb q hdr (serial base n) x zero
    let ans := walk q hdr base d n y
    (ans.1, if d = n+1 then x else ans.2)

def spec (q : Hash) (s : MachineState) (hdr : Word) (base d nonce : Nat) :=
  let x := absorb q hdr (pairTag base nonce) (load s (s.getReg .x6)) (load s (s.getReg .x7))
  walk q hdr base d 7 x

def Span (p : Word) (n : Nat) : Prop := p.toNat % 8 = 0 ∧ p.toNat+n ≤ 2^24

structure Ports (s : MachineState) (hdr : Word) : Prop where
  radix : s.getReg .x3 = 131
  op : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = 0x2040
  header : s.getMem 0x2000 = hdr
  pad : s.getMem 0x2010 = 0

structure Ready (s : MachineState) (hdr : Word) (base d nonce : Nat) (dest : Word) : Prop where
  pc : s.pc = 28712
  even : (s.getReg .x1).toNat % 2 = 0
  ports : Ports s hdr
  left : Span (s.getReg .x6) 24
  right : Span (s.getReg .x7) 24
  record : Span dest 64
  apart : 0x2060 ≤ dest.toNat
  out : s.getReg .x22 = dest
  serial : s.getReg .x4 = w base
  bound : base + 1792 < 2^32
  wanted : s.getReg .x23 = w (256*d)
  degree : d ≤ 7
  tag : s.getReg .x24 = w (nonce*2^32)

def clobbered : List Reg := [.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x18,.x24,.x28,.x29,.x30]

def Outside (z : Word) : Prop := z.toNat < 0x2008 ∨ 0x2060 ≤ z.toNat

structure Done (s t : MachineState) (hdr dest : Word) (pair : Triple × Triple) : Prop where
  pc : t.pc = s.getReg .x1
  ports : Ports t hdr
  regs : RegsPreserved clobbered s t
  frame : ∀ z : Word, Outside z → (z.toNat < dest.toNat ∨ dest.toNat+64 ≤ z.toNat) →
    t.getMem z = s.getMem z
  links : t.getMem (dest+48) = s.getMem (dest+48)
  flag : t.getMem (dest+56) = 131
  root : load t dest = pair.1
  mark : load t (dest+24) = pair.2

end Alias29.U2752.Signer.MenuChain
