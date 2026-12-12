import Projection.Deposit.Cache
import Projection.Reserves.SD_19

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
def rateSD_19 : Flat :=
  flat 229710000000000000 [(0,45),(1,36),(2,28),(3,21),(4,15),(5,10),(6,6),(7,3),(22,36),(23,28),(24,21),(25,15),(26,10),(27,6),(28,3),(44,28),(45,21),(46,15),(47,10),(48,6),(49,3),(66,21),(67,15),(68,10),(69,6),(70,3),(88,15),(89,10),(90,6),(91,3),(110,10),(111,6),(112,3),(132,6),(133,3),(154,3),(440,36),(441,46),(442,45),(447,36)]
    (bundleData% "data/projection/deposit/SD_19p.bin" 2 649)
    (signed 11150372599265311570767859136324180752990208 (bundleData% "data/projection/deposit/SD_19m.bin" 18 1298))
def outSD_19 : Offer := transfer false (signed 205688069665150755269371147819668813122841983204197482918576128 (bundleData% "data/projection/deposit/SD_19o.bin" 26 820))

theorem checkedSD_19 : cleared xSD_19 rateSD_19 outSD_19=true := by native_decide
theorem goodSD_19 (bcl : Selection.Partitions.{u}) : Good.{u} outSD_19 :=
  confirm bcl hSD_19 (clears checkedSD_19)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedSD_19
#print axioms L128.Bound23.Price.Projection.Deposit.goodSD_19
