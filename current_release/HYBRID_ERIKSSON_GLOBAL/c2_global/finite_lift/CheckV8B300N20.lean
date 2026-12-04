import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckV8B300N20 : ∀ j : Fin 20, matrixValid 8 (hosts8.getD (300+j.val) 0) := by decide
end HybridFiniteLift.Catalogue
