import CheckK2B0N2
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem tables2 (i : Fin 2) : bankOK 2 (hosts2.getD (i.val) 0) hosts3 (programs2.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using okCheckK2B0N2 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables2
