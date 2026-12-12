import Projection.Sheet

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false
def sheet_purchase8a : Hinge.Sheet := ⟨true,256,
  bundleData% "data/projection/market/purchase8acounts.bin" 4 2050,
  bundleData% "data/projection/market/purchase8arules.bin" 26 1930,
  bundleData% "data/projection/market/purchase8abiases.bin" 2 98816,
  bundleData% "data/projection/market/purchase8acodes.bin" 1 6512,
  bundleData% "data/projection/market/purchase8aindex.bin" 1 104960,
  bundleData% "data/projection/market/purchase8arates.bin" 2 410,
  (signed 154742504910672534362390528 (bundleData% "data/projection/market/purchase8avalues.bin" 11 353658))⟩
def sale_purchase8a := sheet_purchase8a.market
theorem capacity_purchase8a : sale_purchase8a.terms.size=410 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase8a
