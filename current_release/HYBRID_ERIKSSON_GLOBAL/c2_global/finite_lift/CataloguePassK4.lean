import CheckK4B0N7
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem tables4 (i : Fin 7) : bankOK 4 (hosts4.getD (i.val) 0) hosts5 (programs4.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using okCheckK4B0N7 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables4
