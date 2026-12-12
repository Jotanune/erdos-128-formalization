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

theorem opt1_sound (x : Tag) (s : ℤ) (t : ℝ)
    (hp : 0 ≤ (opt1 x s).val t) : 0 ≤ extraPoly x.rate s (edge*t) (shortN (edge*t)) (shortD (edge*t)) := by
  have he : (opt1 x s).val t = (84375000000000000000:ℝ)*extraPoly x.rate s (edge*t) (shortN (edge*t)) (shortD (edge*t)) := by
    simp only [Poly.val,opt1,extraPoly,Tag.rate,direct,α,δ,fresh,edge,cutoff,shortN,shortD]
    push_cast
    ring
  rw [he] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

end
end L128.Tariff
#print axioms L128.Tariff.opt1_sound
