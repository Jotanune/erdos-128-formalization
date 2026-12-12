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
def sheet_purchase7d : Hinge.Sheet := ⟨false,128,
  bundleData% "data/projection/market/purchase7dcounts.bin" 4 535,
  bundleData% "data/projection/market/purchase7drules.bin" 26 2960,
  bundleData% "data/projection/market/purchase7dbiases.bin" 2 75776,
  bundleData% "data/projection/market/purchase7dcodes.bin" 1 2090,
  bundleData% "data/projection/market/purchase7dindex.bin" 1 13696,
  bundleData% "data/projection/market/purchase7drates.bin" 2 107,
  (signed 187072209578355573530071658587684226515959365500928 (bundleData% "data/projection/market/purchase7dvalues.bin" 21 248418))⟩
def sale_purchase7d := sheet_purchase7d.market
theorem capacity_purchase7d : sale_purchase7d.terms.size=107 := by native_decide
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.capacity_purchase7d
