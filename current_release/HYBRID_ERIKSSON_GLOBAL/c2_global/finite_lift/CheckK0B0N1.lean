import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK0B0N1 : ∀ j : Fin 1, bankOK 0 (hosts0.getD (0+j.val) 0) hosts1 (programs0.getD (0+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
