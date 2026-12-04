import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK5B7N7 : ∀ j : Fin 7, bankOK 5 (hosts5.getD (7+j.val) 0) hosts6 (programs5.getD (7+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
