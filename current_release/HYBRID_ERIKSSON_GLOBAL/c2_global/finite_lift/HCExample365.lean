import HCSparse
import Coverage243
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
open scoped BigOperators
def witnesses365 : List (Equiv.Perm Positions) := [orderOf 2353946 11641406 (by decide) (by decide),orderOf 518938 11641399 (by decide) (by decide),orderOf 2350355 11411582 (by decide) (by decide),orderOf 515347 11411575 (by decide) (by decide)]
theorem cover365 : traverse hc0 (Catalogue.representative 365) (known witnesses365) 8 (fun _ => 0) = true := by decide
theorem total365 : rawTotal hc0 (Catalogue.representative 365) = 1039252 := by
  rw [sparse_total _ _ witnesses365 cover365]
  decide
theorem price365 : orbit8 (host hc0 threshold cap) (Catalogue.representative 365) = 259813/6451200000 := by
  rw [exact_price hc0 _ (by simp [actual]),total365]
  norm_num [evalDen]
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.price365