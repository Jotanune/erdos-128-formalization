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
def sheet_purchase7b : Hinge.Sheet := ⟨false,128,
  bundleData% "data/projection/market/purchase7bcounts.bin" 4 535,
  bundleData% "data/projection/market/purchase7brules.bin" 26 2830,
  bundleData% "data/projection/market/purchase7bbiases.bin" 2 72448,
  bundleData% "data/projection/market/purchase7bcodes.bin" 1 2172,
  bundleData% "data/projection/market/purchase7bindex.bin" 1 13696,
  bundleData% "data/projection/market/purchase7brates.bin" 2 107,
  (signed 187072209578355573530071658587684226515959365500928 (bundleData% "data/projection/market/purchase7bvalues.bin" 21 248562))⟩
def sale_purchase7b := sheet_purchase7b.market
theorem capacity_purchase7b : sale_purchase7b.terms.size=107 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase7b
