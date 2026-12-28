import Uniform2754OrdinaryComputed
import WarmPolicy2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Reentry.Partial Reentry.Partial.Flex Wide.History2754 Wide.History2754.Witness.Discount

-- Keep the historical wordCode interface for the 2,752-byte proof.
def planes : Array Nat := WarmPolicyData2752.planes
def data : Array Nat := WarmPolicyData2752.data

def opcode (q slot h r : Nat) := WarmPolicy2752.code (WarmPolicy2752.policy q slot h) r

def rule (q slot h r : Nat) : Move :=
  if h = 0 then .draw else
  match opcode q slot h r with
  | 1 => .draw
  | 2 => .split ((r+h-1)/h)
  | _ => .stop

def program (q : Nat) (d : Fin 4) : Selection where
  first := rule q d.val
  early := fun j => rule q (4+j.val)
  late := fun j => rule q (8+j.val)
  depth := 521
  fuel7 := 521
  fuel8 := 521

def guide : Guide := fun _ n d _ _ _ _ => program n d

theorem guide_eq (i n d m g r b) : guide i n d m g r b = program n d := rfl

theorem menu_rule (q slot h r : Nat) (hp : 0 < h) (hr : r ≤ 512) :
    let w := WarmPolicy2752.policy q slot h
    rule q slot h r =
      if w.testBit (WarmDemand2752.index r) then .draw
      else if (w >>> 1).testBit (WarmDemand2752.index r) then .split ((r+h-1)/h)
      else .stop := by
  have a := WarmPolicy2752.action q slot h r hr
  dsimp only at a ⊢
  rw [rule,if_neg (by omega : h ≠ 0),opcode]
  simp only [a.2.1,a.2.2]
  generalize WarmPolicy2752.code (WarmPolicy2752.policy q slot h) r = k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
