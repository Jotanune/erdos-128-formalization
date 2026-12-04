import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK1B0N1 : ∀ j : Fin 1, bankOK 1 (hosts1.getD (0+j.val) 0) hosts2 (programs1.getD (0+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
