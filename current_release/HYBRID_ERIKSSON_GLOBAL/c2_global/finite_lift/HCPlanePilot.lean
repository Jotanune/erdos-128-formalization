import HCPlaneCheck
import HCPlaneData0

namespace HybridFiniteLift.HC.Vertical

set_option exponentiation.threshold 2048
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem projection0 : GeometryOK (decodeGeometry outerSlice0) original 0 (otherSlot 0 0) :=
  cached_geometry _ outerCache0 _ _ (by decide) (by decide)

theorem base_edges_pilot : ∀ h : Fin 8, inputOK h.val := by decide

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.projection0
