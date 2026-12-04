import CheckK1B0N1
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem tables1 (i : Fin 1) : bankOK 1 (hosts1.getD (i.val) 0) hosts2 (programs1.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using okCheckK1B0N1 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables1
