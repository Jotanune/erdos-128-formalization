import Projection.Deposit.Cache
import Projection.Reserves.sdAlaw56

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
def ratesdAlaw56 : Flat :=
  flat 17205000000000000 [(0,66),(1,55),(2,45),(3,36),(4,28),(5,21),(6,15),(7,10),(8,6),(9,3),(22,55),(23,45),(24,36),(25,28),(26,21),(27,15),(28,10),(29,6),(30,3),(44,45),(45,36),(46,28),(47,21),(48,15),(49,10),(50,6),(51,3),(66,36),(67,28),(68,21),(69,15),(70,10),(71,6),(72,3),(88,28),(89,21),(90,15),(91,10),(92,6),(93,3),(110,21),(111,15),(112,10),(113,6),(114,3),(132,15),(133,10),(134,6),(135,3),(154,10),(155,6),(156,3),(176,6),(177,3),(198,3),(440,55),(441,67),(442,66),(447,55)]
    (bundleData% "data/projection/deposit/sdAlaw56p.bin" 2 1233)
    (signed 43556142965880123323311949751266331066368 (bundleData% "data/projection/deposit/sdAlaw56m.bin" 17 2466))
def outsdAlaw56 : Offer := transfer true (signed 803469022129495137770981046170581301261101496891396417650688 (bundleData% "data/projection/deposit/sdAlaw56o.bin" 25 820))

theorem checkedsdAlaw56 : cleared xsdAlaw56 ratesdAlaw56 outsdAlaw56=true := by native_decide
theorem goodsdAlaw56 (bcl : Selection.Partitions.{u}) : Good.{u} outsdAlaw56 :=
  confirm bcl hsdAlaw56 (clears checkedsdAlaw56)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedsdAlaw56
#print axioms L128.Bound23.Price.Projection.Deposit.goodsdAlaw56
