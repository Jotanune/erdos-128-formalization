import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK3B0N3 : ∀ j : Fin 3, bankOK 3 (hosts3.getD (0+j.val) 0) hosts4 (programs3.getD (0+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
