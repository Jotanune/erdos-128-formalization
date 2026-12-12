import Even.Totals
import Even.Targets
import Bound23.SumAll

namespace L128.Bound23.Even
open Lanes

def groupThree (p : Program) := p.rows.filter (fun x => x.group == 3)
def paid (p : Program) (start : Nat) : Bool := checkTerms p.slab targets start (groupThree p)

theorem all_prices {p : Program} (hp : p ∈ programs) : ∃ start, paid p start = true := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,by native_decide⟩
  · exact ⟨3,by native_decide⟩
  · exact ⟨6,by native_decide⟩
  · exact ⟨8,by native_decide⟩
  · exact ⟨10,by native_decide⟩
  · exact ⟨12,by native_decide⟩

end L128.Bound23.Even
#print axioms L128.Bound23.Even.all_prices
