import Projection.Deposit.Cache
import Projection.Reserves.scBlaw106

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
def ratescBlaw106 : Flat :=
  flat 69930000 [(22,15),(23,10),(24,6),(25,3),(41,1),(44,10),(45,6),(46,3),(62,1),(66,6),(67,3),(83,1),(88,3),(104,1),(440,15),(441,21),(442,20),(443,19),(444,18),(445,17),(446,16),(447,15)]
    (bundleData% "data/projection/deposit/scBlaw106p.bin" 2 210)
    (signed 11150372599265311570767859136324180752990208 (bundleData% "data/projection/deposit/scBlaw106m.bin" 18 420))
def outscBlaw106 : Offer := transfer true (signed 57896044618658097711785492504343953926634992332820282019728792003956564819968 (bundleData% "data/projection/deposit/scBlaw106o.bin" 32 820))

theorem checkedscBlaw106 : cleared xscBlaw106 ratescBlaw106 outscBlaw106=true := by native_decide
theorem goodscBlaw106 (bcl : Selection.Partitions.{u}) : Good.{u} outscBlaw106 :=
  confirm bcl hscBlaw106 (clears checkedscBlaw106)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedscBlaw106
#print axioms L128.Bound23.Price.Projection.Deposit.goodscBlaw106
