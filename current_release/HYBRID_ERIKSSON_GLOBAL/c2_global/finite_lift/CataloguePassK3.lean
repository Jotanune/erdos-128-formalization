import CheckK3B0N3
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem tables3 (i : Fin 3) : bankOK 3 (hosts3.getD (i.val) 0) hosts4 (programs3.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using okCheckK3B0N3 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables3
