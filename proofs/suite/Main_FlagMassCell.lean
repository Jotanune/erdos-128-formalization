import Main_CutMoments
namespace SparseHalfSuite.FlagMass
noncomputable section

/-- Coefficients in the homogeneous coordinates of a closed interval. -/
def cubic (a b c d : ℝ) : Fin 4→ℝ := ![a^2*c,2*a*b*c+a^2*d,b^2*c+2*a*b*d,b^2*d]
def quartic (a b c d : ℝ) : Fin 5→ℝ :=
  ![a^2*c^2,2*a*b*c^2+2*a^2*c*d,b^2*c^2+4*a*b*c*d+a^2*d^2,2*b^2*c*d+2*a*b*d^2,b^2*d^2]

theorem cubic_comparison (a b c d e f g h K u v : ℝ) (u0 : 0≤u) (v0 : 0≤v)
    (coef : ∀ i,4*cubic e f g h i≤K*cubic a b c d i) :
    4*(e*u+f*v)^2*(g*u+h*v)≤K*(a*u+b*v)^2*(c*u+d*v) := by
  have t0 := mul_le_mul_of_nonneg_right (coef 0) (pow_nonneg u0 3)
  have t1 := mul_le_mul_of_nonneg_right (coef 1) (mul_nonneg (sq_nonneg u) v0)
  have t2 := mul_le_mul_of_nonneg_right (coef 2) (mul_nonneg u0 (sq_nonneg v))
  have t3 := mul_le_mul_of_nonneg_right (coef 3) (pow_nonneg v0 3)
  simp [cubic] at t0 t1 t2 t3
  linarith only [t0,t1,t2,t3]

theorem quartic_comparison (a b c d e f g h K u v : ℝ) (u0 : 0≤u) (v0 : 0≤v)
    (coef : ∀ i,4*quartic e f g h i≤K*quartic a b c d i) :
    4*(e*u+f*v)^2*(g*u+h*v)^2≤K*(a*u+b*v)^2*(c*u+d*v)^2 := by
  have t0 := mul_le_mul_of_nonneg_right (coef 0) (pow_nonneg u0 4)
  have t1 := mul_le_mul_of_nonneg_right (coef 1) (mul_nonneg (pow_nonneg u0 3) v0)
  have t2 := mul_le_mul_of_nonneg_right (coef 2) (mul_nonneg (sq_nonneg u) (sq_nonneg v))
  have t3 := mul_le_mul_of_nonneg_right (coef 3) (mul_nonneg u0 (pow_nonneg v0 3))
  have t4 := mul_le_mul_of_nonneg_right (coef 4) (pow_nonneg v0 4)
  simp [quartic] at t0 t1 t2 t3 t4
  linarith only [t0,t1,t2,t3,t4]

def massGuard (z K D m : ℝ) : Prop :=
  4*m^2*(1/2-m)≤K*(z-m)^2*(1-m) ∧ 4*m^2*(1/2-m)^2≤D*(z-m)^2*(1-m)^2

theorem mass_cell {z K D l h m : ℝ} (width : l<h) (left : l≤m) (right : m≤h)
    (cross : ∀ i,4*cubic l h (1/2-l) (1/2-h) i≤K*cubic (z-l) (z-h) (1-l) (1-h) i)
    (outside : ∀ i,4*quartic l h (1/2-l) (1/2-h) i≤D*quartic (z-l) (z-h) (1-l) (1-h) i) :
    massGuard z K D m := by
  let v := (m-l)/(h-l)
  let u := 1-v
  have hp := sub_pos.mpr width
  have v0 : 0≤v := div_nonneg (sub_nonneg.mpr left) hp.le
  have u0 : 0≤u := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith only [right]))
  have mv : l*u+h*v=m := by dsimp [u,v];field_simp;ring
  have sh (a : ℝ) : (a-l)*u+(a-h)*v=a-m := by dsimp only [u] at mv ⊢;linear_combination -mv
  have b := cubic_comparison _ _ _ _ _ _ _ _ K u v u0 v0 cross
  have d := quartic_comparison _ _ _ _ _ _ _ _ D u v u0 v0 outside
  simp only [mv,sh] at b d
  exact ⟨b,d⟩
end
end SparseHalfSuite.FlagMass
#print axioms SparseHalfSuite.FlagMass.cubic_comparison
#print axioms SparseHalfSuite.FlagMass.quartic_comparison
#print axioms SparseHalfSuite.FlagMass.mass_cell
