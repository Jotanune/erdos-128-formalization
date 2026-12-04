import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK6B20N5 : ∀ j : Fin 5, bankOK 6 (hosts6.getD (20+j.val) 0) hosts7 (programs6.getD (20+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
