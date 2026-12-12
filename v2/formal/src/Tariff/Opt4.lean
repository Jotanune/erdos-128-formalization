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

theorem opt4_sound (x : Tag) (s : ℤ) (t : ℝ)
    (hp : 0 ≤ (opt4 x s).val t) : 0 ≤ flatPoly x.rate s (edge+(1-edge)*t) (thirdN (edge+(1-edge)*t)) 1 := by
  have he : (opt4 x s).val t = (15625000000000000000:ℝ)*flatPoly x.rate s (edge+(1-edge)*t) (thirdN (edge+(1-edge)*t)) 1 := by
    simp only [Poly.val,opt4,flatPoly,Tag.rate,direct,α,δ,fresh,edge,cutoff,thirdN,Potential.cub,Potential.a,Potential.v,Potential.c]
    push_cast
    ring
  rw [he] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

end
end L128.Tariff
#print axioms L128.Tariff.opt4_sound
