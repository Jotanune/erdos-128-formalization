import Projection.Letters.All
import Projection.Incomes.a
import Projection.Incomes.b
import Projection.Incomes.c
import Projection.Incomes.d
import Projection.Incomes.e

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
open Lanes
theorem nominee (i : ℕ) : Nine.Certified.{u} (nomination i) := by
  unfold nomination
  split
  · exact income_a
  · split
    · exact income_b
    · split
      · exact income_c
      · split
        · exact income_d
        · exact income_e

theorem nine (bcl : Selection.Partitions.{u}) {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .nine p.slab)) :=
  Nine.collected all_nine nominee hp bcl
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.nominee
#print axioms L128.Bound23.Price.Projection.nine
