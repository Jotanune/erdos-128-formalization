import Projection.Deposit.Cache
import Projection.Reserves.SC_45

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
def rateSC_45 : Flat :=
  flat 933660000 [(22,15),(23,10),(24,6),(25,3),(41,1),(44,10),(45,6),(46,3),(62,1),(66,6),(67,3),(83,1),(88,3),(104,1),(440,15),(441,21),(442,20),(443,19),(444,18),(445,17),(446,16),(447,15)]
    (bundleData% "data/projection/deposit/SC_45p.bin" 2 210)
    (signed 43556142965880123323311949751266331066368 (bundleData% "data/projection/deposit/SC_45m.bin" 17 420))
def outSC_45 : Offer := transfer false (signed 57896044618658097711785492504343953926634992332820282019728792003956564819968 (bundleData% "data/projection/deposit/SC_45o.bin" 32 820))

theorem checkedSC_45 : cleared xSC_45 rateSC_45 outSC_45=true := by native_decide
theorem goodSC_45 (bcl : Selection.Partitions.{u}) : Good.{u} outSC_45 :=
  confirm bcl hSC_45 (clears checkedSC_45)
end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.checkedSC_45
#print axioms L128.Bound23.Price.Projection.Deposit.goodSC_45
