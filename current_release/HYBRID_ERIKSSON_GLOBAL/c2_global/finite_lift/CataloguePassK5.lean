import CheckK5B0N7
import CheckK5B7N7
import CoverageGlue
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem mergeK5_0_14 : ∀ j : Fin 14, bankOK 5 (hosts5.getD (0+j.val) 0) hosts6 (programs5.getD (0+j.val) #[]) :=
  joinRange (P := fun i => bankOK 5 (hosts5.getD (i) 0) hosts6 (programs5.getD (i) #[])) 0 7 7 okCheckK5B0N7 okCheckK5B7N7
theorem tables5 (i : Fin 14) : bankOK 5 (hosts5.getD (i.val) 0) hosts6 (programs5.getD (i.val) #[]) := by
  simpa only [Nat.zero_add] using mergeK5_0_14 i
end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.tables5
