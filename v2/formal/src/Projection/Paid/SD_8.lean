import Projection.Deposit.Cache
import Projection.Reserves.SD_8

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
namespace Deposit
def rateSD_8 : Flat :=
  flat 11485500000000 [(0,55),(1,45),(2,36),(3,28),(4,21),(5,15),(6,10),(7,6),(8,3),(22,45),(23,36),(24,28),(25,21),(26,15),(27,10),(28,6),(29,3),(44,36),(45,28),(46,21),(47,15),(48,10),(49,6),(50,3),(66,28),(67,21),(68,15),(69,10),(70,6),(71,3),(88,21),(89,15),(90,10),(91,6),(92,3),(110,15),(111,10),(112,6),(113,3),(132,10),(133,6),(134,3),(154,6),(155,3),(176,3),(440,45),(441,56),(442,55),(447,45)]
    (bundleData% "data/projection/deposit/SD_8p.bin" 2 906)
    (signed 170141183460469231731687303715884105728 (bundleData% "data/projection/deposit/SD_8m.bin" 16 1812))
def outSD_8 : Offer := transfer false (signed 3138550867693340381917894711603833208051177722232017256448 (bundleData% "data/projection/deposit/SD_8o.bin" 24 820))

theorem checkedSD_8 : cleared xSD_8 rateSD_8 outSD_8=true := by native_decide
theorem goodSD_8 (bcl : Selection.Partitions.{u}) : Good.{u} outSD_8 :=
  confirm bcl hSD_8 (clears checkedSD_8)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedSD_8
#print axioms L128.Bound23.Price.Projection.Deposit.goodSD_8
