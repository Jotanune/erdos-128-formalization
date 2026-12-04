import CheckK0B0N1
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem tables0 (i : Fin 1) : bankOK 0 (hosts0.getD (i.val) 0) hosts1 (programs0.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using okCheckK0B0N1 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables0
