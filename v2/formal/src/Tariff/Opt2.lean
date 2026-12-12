import Tariff.Options
import Tariff.Paid

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem opt2_sound (x : Tag) (s : ℤ) (t : ℝ)
    (hp : 0 ≤ (opt2 x s).val t) : 0 ≤ flatPoly x.rate s (edge+(1-edge)*t) (longN (edge+(1-edge)*t)) longD := by
  have he : (opt2 x s).val t = (7812500000000000000000:ℝ)*flatPoly x.rate s (edge+(1-edge)*t) (longN (edge+(1-edge)*t)) longD := by
    simp only [Poly.val,opt2,flatPoly,Tag.rate,direct,α,δ,fresh,edge,cutoff,longN,longD]
    push_cast
    ring
  rw [he] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

end
end L128.Tariff
#print axioms L128.Tariff.opt2_sound
