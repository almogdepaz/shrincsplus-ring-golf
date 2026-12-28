import WarmRegistry2752
import WarmRegion2752
import WarmPolicy2752
namespace WarmFeeProbe2752
open WarmFee2752 WarmBanks2752
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65536

def input : WarmSource2752.Input := ⟨12,0xb05db05db05db05db05db05db05db05db05db05db05db05db05db05db05db05db05db05db05db05db05cb05cb05cb05cb05db05db05db05db05cb05bb05bb05ab059b059a059905b805e7064106010541048103c103010241018000c,WarmPolicy2752.policy 12,false⟩

def books := WarmRegistry2752.books 12

def weights : Weights :=
  let f := WarmAction2752.fact
  ⟨fun n k => f n/(f k*f (n-k)), fun n k => f n/f (n-k), f⟩

def cell : Cell := ⟨1,1,8,0,0,4,4⟩

theorem ok : check books input cell = true := by decide +kernel

theorem exact_price : WarmRegion2752.price weights books input cell 0 = 0x5e588b5e011a6ec2a7c26a61b2fc1ab47f3ccc6b2d538a94d4dc9ba68ca0fcd67e60d8ccff771ae4ac9c104c00602a0eebb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  by decide +kernel

theorem raw_price : fee weights rawFront rawRear input cell 0 = 0x5e588b5e011a6ec2a7c26a61b2fc1ab47f3ccc6b2d538a94d4dc9ba68ca0fcd67e60d8ccff771ae4ac9c104c00602a0eebb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  (WarmRegion2752.price_eq weights (by decide) (by decide) ok 0).symm.trans exact_price

end WarmFeeProbe2752
