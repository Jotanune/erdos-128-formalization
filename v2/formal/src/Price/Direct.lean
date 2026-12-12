import Bound23.SumAll
import Price.Direct.PaidA
import Price.Direct.PaidB
import Price.Direct.PaidC
import Price.Direct.PaidD
import Price.Direct.PaidE
import Price.Direct.PaidF
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def directSize (s : Slab) : ℕ :=
  if s.support.key = "Lower" ∨ s.support.key = "West" then 1672
  else if s.support.key = "UpperA" ∨ s.support.key = "UpperB" then 1002
  else if s.support.key = "Tail" then 1056 else 0
def belongs (s : Slab) := useRule (directSize s)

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
    [1672,1672,0,1002,1002,1056] := by decide +kernel
#print axioms prices
#print axioms lengths
end L128.Bound23.Price.Direct
