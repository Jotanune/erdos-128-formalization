import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckK7B106N1 : ∀ j : Fin 1, bankOK 7 (hosts7.getD (106+j.val) 0) hosts8 (programs7.getD (106+j.val) #[]) := by decide
end HybridFiniteLift.Catalogue
