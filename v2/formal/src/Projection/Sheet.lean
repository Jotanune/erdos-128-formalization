import Projection.Market

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


namespace Hinge

structure Sheet where
  fixed : Bool
  width : ℕ
  counts : Array ℕ
  rules : Array ℕ
  biases : Array ℕ
  codes : Array ℕ
  lookup : Array ℕ
  rates : Array ℕ
  signed : Array ℤ

namespace Sheet
def optionAt (s : Sheet) (i : ℕ) : OptionField :=
  let v:=fun j=>s.rules[10*i+j]?.getD 0
  let a:=2*i*s.width
  ⟨⟨v 0,v 2,s.biases.extract a (a+s.width)⟩,
   ⟨v 1,v 3,s.biases.extract (a+s.width) (a+2*s.width)⟩,
   v 4,v 5,v 6,v 7,v 8,v 9⟩

def menuAt (s : Sheet) (i : ℕ) : Menu :=
  let v:=fun j=>s.counts[5*i+j]?.getD 0
  let rule:=((List.range (v 1-v 0)).map fun j=>s.optionAt (v 0+j))
  ⟨rule,s.codes.extract (v 2) (v 3),s.lookup.extract (i*s.width) ((i+1)*s.width),v 4⟩

def listPrices (s : Sheet) :=
  if s.fixed then s.signed.map Blend.const else
  ((List.range (s.signed.size/3)).map fun i=>
    (⟨s.signed[3*i]?.getD 0,s.signed[3*i+1]?.getD 0,s.signed[3*i+2]?.getD 0⟩ : Blend)).toArray

def market (s : Sheet) : Market :=
  ⟨s.fixed,((List.range s.rates.size).map s.menuAt).toArray,s.rates,s.listPrices⟩
end Sheet
end Hinge

end
end L128.Bound23.Price.Projection
