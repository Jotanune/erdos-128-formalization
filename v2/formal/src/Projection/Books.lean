import Projection.Reader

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

def h8 : Family := bundleData% "data/projection/book8.bin" 16 410
def h9 : Family := bundleData% "data/projection/book9.bin" 16 1897
def h10 : Family := bundleData% "data/projection/book10.bin" 16 12172

theorem size8 : h8.size=410 := by decide +kernel
theorem size9 : h9.size=1897 := by decide +kernel
theorem size10 : h10.size=12172 := by decide +kernel

theorem compare8 : (each 410 fun i=>each 8 fun j=>each 8 fun k=>
    graph h8 i j k==edge (book8.get i) j k)=true := by decide +kernel

theorem start8 : Complete.{u} 8 h8 := by
  intro V G tf x
  obtain ⟨i,hi,σ,hσ⟩:=cover8 G ∅ tf (fun _=>rfl) x
  refine ⟨i,?_,σ,?_⟩
  · rw [size8];exact hi
  intro j k
  rw [beq_iff_eq.mp (each_iff.mp (each_iff.mp (each_iff.mp compare8 i hi) j j.isLt) k k.isLt)]
  exact hσ.2 j k

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.size8
#print axioms L128.Bound23.Price.Projection.size9
#print axioms L128.Bound23.Price.Projection.size10
#print axioms L128.Bound23.Price.Projection.compare8
#print axioms L128.Bound23.Price.Projection.start8
