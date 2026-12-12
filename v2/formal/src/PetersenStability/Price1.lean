import PetersenStability.Activation

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype
theorem price1 : ∀l b J,Checked 1 l b J := by decide +kernel

end
end L128.PetersenStability
#print axioms L128.PetersenStability.price1

