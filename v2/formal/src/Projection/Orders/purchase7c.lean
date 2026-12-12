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
def sheet_purchase7c : Hinge.Sheet := ⟨false,128,
  bundleData% "data/projection/market/purchase7ccounts.bin" 4 535,
  bundleData% "data/projection/market/purchase7crules.bin" 26 2900,
  bundleData% "data/projection/market/purchase7cbiases.bin" 2 74240,
  bundleData% "data/projection/market/purchase7ccodes.bin" 1 2052,
  bundleData% "data/projection/market/purchase7cindex.bin" 1 13696,
  bundleData% "data/projection/market/purchase7crates.bin" 2 107,
  (signed 187072209578355573530071658587684226515959365500928 (bundleData% "data/projection/market/purchase7cvalues.bin" 21 238284))⟩
def sale_purchase7c := sheet_purchase7c.market
theorem capacity_purchase7c : sale_purchase7c.terms.size=107 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase7c
