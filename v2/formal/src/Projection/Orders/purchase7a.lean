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
def sheet_purchase7a : Hinge.Sheet := ⟨false,128,
  bundleData% "data/projection/market/purchase7acounts.bin" 4 535,
  bundleData% "data/projection/market/purchase7arules.bin" 26 3480,
  bundleData% "data/projection/market/purchase7abiases.bin" 2 89088,
  bundleData% "data/projection/market/purchase7acodes.bin" 1 2408,
  bundleData% "data/projection/market/purchase7aindex.bin" 1 13696,
  bundleData% "data/projection/market/purchase7arates.bin" 2 107,
  (signed 187072209578355573530071658587684226515959365500928 (bundleData% "data/projection/market/purchase7avalues.bin" 21 291372))⟩
def sale_purchase7a := sheet_purchase7a.market
theorem capacity_purchase7a : sale_purchase7a.terms.size=107 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase7a
