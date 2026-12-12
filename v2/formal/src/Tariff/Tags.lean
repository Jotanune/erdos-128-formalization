import Tariff.Subdivide

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

structure Tag where
  a : ℤ
  k : ℤ
  L : ℤ
  c : ℤ
  deriving DecidableEq

def Tag.rate (x : Tag) : Rate :=
  ⟨(x.a:ℚ)/1000,(x.k:ℚ)/4000000,(x.L:ℚ)/4,(x.c:ℚ)/100000000⟩
def Tag.inside (x : Tag) (s : ℤ) := decide (-2≤s*x.L ∧ s*x.L≤2)

end
end L128.Tariff

