import Projection.Stabilizers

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
def rootPerm1 := (bundleData% "data/projection/perm1.bin" 8 1).toList
theorem rootPerm1_ok : Host.complete 1 rootPerm1=true := by decide +kernel
def rootPerm2 := (bundleData% "data/projection/perm2.bin" 8 2).toList
theorem rootPerm2_ok : Host.complete 2 rootPerm2=true := by decide +kernel
def rootPerm3 := (bundleData% "data/projection/perm3.bin" 8 6).toList
theorem rootPerm3_ok : Host.complete 3 rootPerm3=true := by decide +kernel
def rootPerm4 := (bundleData% "data/projection/perm4.bin" 8 24).toList
theorem rootPerm4_ok : Host.complete 4 rootPerm4=true := by decide +kernel
def rootPerm5 := (bundleData% "data/projection/perm5.bin" 8 120).toList
theorem rootPerm5_ok : Host.complete 5 rootPerm5=true := by decide +kernel
def rootPerm7 := (bundleData% "data/projection/perm7.bin" 8 5040).toList
theorem rootPerm7_ok : Host.complete 7 rootPerm7=true := by native_decide
def decode1 (x : ℕ) := if x=1 then 0 else 0
theorem hash1 : (each book1.size fun h=>decode1 (score 1 (edge (book1.get h))) == h)=true := by decide +kernel
def decode3 (x : ℕ) := if x=9 then 0 else if x=2405395009 then 1 else if x=22013458693 then 2 else 0
theorem hash3 : (each book3.size fun h=>decode3 (score 3 (edge (book3.get h))) == h)=true := by decide +kernel
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.rootPerm1_ok
#print axioms L128.Bound23.Price.Projection.rootPerm2_ok
#print axioms L128.Bound23.Price.Projection.rootPerm3_ok
#print axioms L128.Bound23.Price.Projection.rootPerm4_ok
#print axioms L128.Bound23.Price.Projection.rootPerm5_ok
#print axioms L128.Bound23.Price.Projection.rootPerm7_ok
#print axioms L128.Bound23.Price.Projection.hash1
#print axioms L128.Bound23.Price.Projection.hash3
