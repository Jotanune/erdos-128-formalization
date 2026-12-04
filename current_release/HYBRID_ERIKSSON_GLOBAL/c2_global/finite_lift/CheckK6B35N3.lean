import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK6B35N3 : ∀ j : Fin 3, bankOK 6 (hosts6.getD (35+j.val) 0) hosts7 (programs6.getD (35+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
