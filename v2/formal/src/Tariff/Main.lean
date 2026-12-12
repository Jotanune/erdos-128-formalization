import Tariff.Sound
import Tariff.Matching
import Tariff.Guarded

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

theorem rates_valid (r : Rate) (h : r ∈ rates) : Valid.{u} r := by
  rw [←matching] at h
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
  exact verified_valid (List.all_eq_true.mp guarded x hx)

end
end L128.Tariff
#check L128.Tariff.rates_valid
#print axioms L128.Tariff.rates_valid
