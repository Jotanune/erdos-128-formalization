import CatalogueData
namespace HybridFiniteLift.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem okCheckV8B400N10 : ∀ j : Fin 10, matrixValid 8 (hosts8.getD (400+j.val) 0) := by decide
end HybridFiniteLift.Catalogue
