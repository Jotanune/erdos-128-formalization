import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK2B0N2 : ∀ j : Fin 2, bankOK 2 (hosts2.getD (0+j.val) 0) hosts3 (programs2.getD (0+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
