import Projection.Deposit.Cache
import Projection.Reserves.SD_9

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
def rateSD_9 : Flat :=
  flat 22971000000000 [(0,91),(1,78),(2,66),(3,55),(4,45),(5,36),(6,28),(7,21),(8,15),(9,10),(10,6),(11,3),(22,78),(23,66),(24,55),(25,45),(26,36),(27,28),(28,21),(29,15),(30,10),(31,6),(32,3),(44,66),(45,55),(46,45),(47,36),(48,28),(49,21),(50,15),(51,10),(52,6),(53,3),(66,55),(67,45),(68,36),(69,28),(70,21),(71,15),(72,10),(73,6),(74,3),(88,45),(89,36),(90,28),(91,21),(92,15),(93,10),(94,6),(95,3),(110,36),(111,28),(112,21),(113,15),(114,10),(115,6),(116,3),(132,28),(133,21),(134,15),(135,10),(136,6),(137,3),(154,21),(155,15),(156,10),(157,6),(158,3),(176,15),(177,10),(178,6),(179,3),(198,10),(199,6),(200,3),(220,6),(221,3),(242,3),(440,78),(441,92),(442,91),(447,78)]
    (bundleData% "data/projection/deposit/SD_9p.bin" 2 2146)
    (signed 170141183460469231731687303715884105728 (bundleData% "data/projection/deposit/SD_9m.bin" 16 4292))
def outSD_9 : Offer := transfer false (signed 3138550867693340381917894711603833208051177722232017256448 (bundleData% "data/projection/deposit/SD_9o.bin" 24 820))

theorem checkedSD_9 : cleared xSD_9 rateSD_9 outSD_9=true := by native_decide
theorem goodSD_9 (bcl : Selection.Partitions.{u}) : Good.{u} outSD_9 :=
  confirm bcl hSD_9 (clears checkedSD_9)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedSD_9
#print axioms L128.Bound23.Price.Projection.Deposit.goodSD_9
