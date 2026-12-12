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
def sheet_purchase7e : Hinge.Sheet := ⟨false,128,
  bundleData% "data/projection/market/purchase7ecounts.bin" 4 535,
  bundleData% "data/projection/market/purchase7erules.bin" 26 2740,
  bundleData% "data/projection/market/purchase7ebiases.bin" 2 70144,
  bundleData% "data/projection/market/purchase7ecodes.bin" 1 2201,
  bundleData% "data/projection/market/purchase7eindex.bin" 1 13696,
  bundleData% "data/projection/market/purchase7erates.bin" 2 107,
  (signed 187072209578355573530071658587684226515959365500928 (bundleData% "data/projection/market/purchase7evalues.bin" 21 260436))⟩
def sale_purchase7e := sheet_purchase7e.market
theorem capacity_purchase7e : sale_purchase7e.terms.size=107 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase7e
