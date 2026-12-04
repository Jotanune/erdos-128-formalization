import Main_ColoredFullPrice
open Finset
namespace SparseHalfSuite.ColoredCuts
noncomputable section

def ceilQuot (a b : ℤ):ℤ:=-((-a)/b)

/-- Directed rounding of a signed numerator, including on negative rows. -/
theorem upward_quotient (a b : ℤ) (den : 0<b) : (a:ℝ)/(b:ℝ)≤(ceilQuot a b:ℤ):=by
  apply (div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast den)).mpr
  have lower:=Int.ediv_mul_le (-a) den.ne'
  have bound : a≤ceilQuot a b*b:=by unfold ceilQuot;linarith only [lower]
  exact_mod_cast bound

theorem upward_sum {J : Type} [Fintype J] (num den : J→ℤ) (pos : ∀ j,0<den j) {s : ℤ} (scale : 0<s) :
    (∑ j,(num j:ℝ)/(den j:ℝ)) ≤ (↑(∑ j,ceilQuot (s*num j) (den j)):ℝ)/s := by
  apply (le_div_iff₀ (show (0:ℝ)<s by exact_mod_cast scale)).mpr
  push_cast;rw [sum_mul]
  apply sum_le_sum;intro j _
  apply le_trans _ (upward_quotient (s*num j) (den j) (pos j))
  push_cast;apply le_of_eq;ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.upward_quotient
#print axioms SparseHalfSuite.ColoredCuts.upward_sum
