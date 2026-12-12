import Bound23.SumAll
import Operator.Binder.PaidA
import Operator.Binder.PaidB
import Operator.Binder.PaidC
import Operator.Binder.PaidD
import Operator.Binder.PaidE
import Operator.Binder.PaidF
namespace L128.Bound23.Operator.Data
open Price Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem prices {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact portionA
  · exact portionB
  · exact portionC
  · exact portionD
  · exact portionE
  · exact portionF

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [1170,1170,0,185,185,210] := by decide +kernel
#print axioms prices
#print axioms lengths
end L128.Bound23.Operator.Data
