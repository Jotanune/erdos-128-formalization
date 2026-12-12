import Projection.Deposit.Cache
import Projection.Reserves.scBlaw107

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
def ratescBlaw107 : Flat :=
  flat 69930000 [(22,15),(23,10),(24,6),(25,3),(41,1),(44,10),(45,6),(46,3),(62,1),(66,6),(67,3),(83,1),(88,3),(104,1),(440,15),(441,21),(442,20),(443,19),(444,18),(445,17),(446,16),(447,15)]
    (bundleData% "data/projection/deposit/scBlaw107p.bin" 2 210)
    (signed 11150372599265311570767859136324180752990208 (bundleData% "data/projection/deposit/scBlaw107m.bin" 18 420))
def outscBlaw107 : Offer := transfer true (signed 57896044618658097711785492504343953926634992332820282019728792003956564819968 (bundleData% "data/projection/deposit/scBlaw107o.bin" 32 820))

theorem checkedscBlaw107 : cleared xscBlaw107 ratescBlaw107 outscBlaw107=true := by native_decide
theorem goodscBlaw107 (bcl : Selection.Partitions.{u}) : Good.{u} outscBlaw107 :=
  confirm bcl hscBlaw107 (clears checkedscBlaw107)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedscBlaw107
#print axioms L128.Bound23.Price.Projection.Deposit.goodscBlaw107
