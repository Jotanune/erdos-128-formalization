import Main_SignatureSelectors
open Finset R3Spectral
namespace SparseHalfSuite.Signatures
noncomputable section

def quadratic (a b c : ℚ) (x : ℝ):=(a:ℝ)*x^2+b*x+c

/-- At every real point of a rational interval a rational point has at
most the same quadratic price. This also covers a flat objective. -/
theorem rational_quadratic_choice (a b c l u : ℚ) (x : ℝ) (xl : (l:ℝ)≤x) (xu : x≤(u:ℝ)) :
    ∃ r : ℚ,l≤r ∧ r≤u ∧ quadratic a b c r≤quadratic a b c x := by
  have lu : l≤u:=Rat.cast_le.mp (xl.trans xu)
  have diff (s t : ℝ) : quadratic a b c t-quadratic a b c s=(t-s)*((a:ℝ)*(s+t)+b):=by unfold quadratic;ring
  rcases le_or_gt a 0 with concave|convex
  · have an : (a:ℝ)≤0:=by exact_mod_cast concave
    by_cases slope : 0≤(a:ℝ)*((l:ℝ)+x)+b
    · exact ⟨l,le_rfl,lu,sub_nonneg.mp (by rw [diff];exact mul_nonneg (sub_nonneg.mpr xl) slope)⟩
    · have edge : (a:ℝ)*(x+u)+b≤0:=by
        linarith only [le_of_not_ge slope,mul_nonpos_of_nonpos_of_nonneg an (sub_nonneg.mpr (xl.trans xu))]
      have sign:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xu) edge
      exact ⟨u,lu,le_rfl,sub_nonpos.mp (by rwa [diff])⟩
  · let v:=-b/(2*a)
    have ap : 0<(a:ℝ):=by exact_mod_cast convex
    have root : 2*(a:ℝ)*(v:ℝ)+(b:ℝ)=0:=by dsimp only [v];push_cast;field_simp;ring
    have square (s : ℝ) : quadratic a b c s=quadratic a b c v+(a:ℝ)*(s-(v:ℝ))^2:=by
      have zero:=congrArg (fun z : ℝ=>z*(s-(v:ℝ))) root
      dsimp only at zero;unfold quadratic;nlinarith only [zero]
    by_cases lv : v<l
    · have vr:(v:ℝ)≤l:=Rat.cast_le.mpr lv.le
      refine ⟨l,le_rfl,lu,?_⟩
      rw [square l,square x];apply add_le_add_left;apply mul_le_mul_of_nonneg_left _ ap.le
      exact pow_le_pow_left₀ (sub_nonneg.mpr vr) (sub_le_sub_right xl _) 2
    · by_cases uv : u<v
      · have vr:(u:ℝ)≤v:=Rat.cast_le.mpr uv.le
        refine ⟨u,lu,le_rfl,?_⟩
        rw [square u,square x,show ((u:ℝ)-v)^2=((v:ℝ)-u)^2 by ring,show (x-(v:ℝ))^2=((v:ℝ)-x)^2 by ring]
        apply add_le_add_left;apply mul_le_mul_of_nonneg_left _ ap.le
        exact pow_le_pow_left₀ (sub_nonneg.mpr vr) (sub_le_sub_left xu _) 2
      · refine ⟨v,le_of_not_gt lv,le_of_not_gt uv,?_⟩
        rw [square x];exact le_add_of_nonneg_right (mul_nonneg ap.le (sq_nonneg _))
end
end SparseHalfSuite.Signatures
#print axioms SparseHalfSuite.Signatures.rational_quadratic_choice
