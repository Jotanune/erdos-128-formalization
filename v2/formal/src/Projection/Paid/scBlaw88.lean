import Projection.Deposit.Cache
import Projection.Reserves.scBlaw88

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
def ratescBlaw88 : Flat :=
  flat 69930000 [(22,15),(23,10),(24,6),(25,3),(41,1),(44,10),(45,6),(46,3),(62,1),(66,6),(67,3),(83,1),(88,3),(104,1),(440,15),(441,21),(442,20),(443,19),(444,18),(445,17),(446,16),(447,15)]
    (bundleData% "data/projection/deposit/scBlaw88p.bin" 2 210)
    (signed 43556142965880123323311949751266331066368 (bundleData% "data/projection/deposit/scBlaw88m.bin" 17 420))
def outscBlaw88 : Offer := transfer true (signed 57896044618658097711785492504343953926634992332820282019728792003956564819968 (bundleData% "data/projection/deposit/scBlaw88o.bin" 32 820))

theorem checkedscBlaw88 : cleared xscBlaw88 ratescBlaw88 outscBlaw88=true := by native_decide
theorem goodscBlaw88 (bcl : Selection.Partitions.{u}) : Good.{u} outscBlaw88 :=
  confirm bcl hscBlaw88 (clears checkedscBlaw88)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedscBlaw88
#print axioms L128.Bound23.Price.Projection.Deposit.goodscBlaw88
