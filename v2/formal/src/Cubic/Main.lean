import Bound23.SumAll
import Cubic.Binder.PaidA
import Cubic.Binder.PaidB
import Cubic.Binder.PaidC
import Cubic.Binder.PaidD
import Cubic.Binder.PaidE
import Cubic.Binder.PaidF
namespace L128.Bound23.Cubic.Data
open Price Lanes Operator
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem prices (bcl : Selection.Partitions.{u}) {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (Cubic.belongs p.slab)) := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact portionA
  · exact portionB
  · exact portionC
  · exact portionD bcl
  · exact portionE
  · exact portionF bcl

theorem lengths : programs.map (fun p => (p.rows.filter (Cubic.belongs p.slab)).length) =
    [0,0,0,320,0,80] := by decide +kernel
#print axioms prices
#print axioms lengths
end L128.Bound23.Cubic.Data
