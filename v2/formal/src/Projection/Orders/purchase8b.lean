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
def sheet_purchase8b : Hinge.Sheet := ⟨true,256,
  bundleData% "data/projection/market/purchase8bcounts.bin" 4 2050,
  bundleData% "data/projection/market/purchase8brules.bin" 26 2480,
  bundleData% "data/projection/market/purchase8bbiases.bin" 2 126976,
  bundleData% "data/projection/market/purchase8bcodes.bin" 1 7124,
  bundleData% "data/projection/market/purchase8bindex.bin" 1 104960,
  bundleData% "data/projection/market/purchase8brates.bin" 2 410,
  (signed 154742504910672534362390528 (bundleData% "data/projection/market/purchase8bvalues.bin" 11 377182))⟩
def sale_purchase8b := sheet_purchase8b.market
theorem capacity_purchase8b : sale_purchase8b.terms.size=410 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase8b
