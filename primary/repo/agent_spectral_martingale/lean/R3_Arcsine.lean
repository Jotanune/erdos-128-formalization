import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Real Set
namespace R3Arcsine
noncomputable section
def g (x : ℝ) := x/√(1-x^2)+2*x-3*arcsin x
private theorem gd (x : ℝ) (lo : 0≤x) (hi : x<1) :
    HasDerivAt g ((1/√(1-x^2)-1)^2*(1/√(1-x^2)+2)) x := by
  have hp : 0<1-x^2 := by nlinarith
  have yn := Real.sqrt_pos.2 hp
  have yy := Real.sq_sqrt hp.le
  have h : HasDerivAt (fun t : ℝ => 1-t^2) (-2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_sub 1 using 1 <;> simp <;> ring
  have d := (((hasDerivAt_id x).div (h.sqrt hp.ne') yn.ne').add
      ((hasDerivAt_id x).const_mul 2)).sub ((hasDerivAt_arcsin (by linarith) hi.ne).const_mul 3)
  convert d using 1
  dsimp
  generalize hs : √(1-x^2)=s at yn yy ⊢
  have num : s-x*(-2*x/(2*s))=1/s := by
    field_simp [yn.ne']
    nlinarith only [yy]
  simp only [one_mul] at *
  rw [num]
  field_simp [yn.ne'] <;> ring

private theorem g_nonneg (x : ℝ) (lo : 0≤x) (hi : x<1) : 0≤g x := by
  have d (t : ℝ) (h : t∈Icc 0 x) := gd t h.1 (lt_of_le_of_lt h.2 hi)
  have mono : MonotoneOn g (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' :=fun t => (1/√(1-t^2)-1)^2*(1/√(1-t^2)+2)) (convex_Icc 0 x)
    · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (d t (interior_subset ht)).hasDerivWithinAt
    · intro t ht;positivity
  have h := mono (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,lo⟩) ⟨lo,le_rfl⟩ lo
  simpa [g] using h

def ratio (x : ℝ) := (arcsin x-x)/x^3
theorem cubic (x : ℝ) (lo : 0≤x) (hi : x≤1) :
    arcsin x-x ≤ (π/2-1)*x^3 := by
  rcases lo.eq_or_lt with h|hx
  · subst x;simp
  have d (t : ℝ) (lo : 0<t) (hi : t<1) : HasDerivAt ratio (g t/t^4) t := by
    have H := ((hasDerivAt_arcsin (by linarith) hi.ne).sub (hasDerivAt_id t)).div
       ((hasDerivAt_id t).pow 3) (pow_ne_zero 3 lo.ne')
    convert H using 1
    unfold g
    dsimp
    field_simp
    ring
  have mono : MonotoneOn ratio (Icc x 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => g t/t^4) (convex_Icc x 1)
    · intro t ht
      exact ((continuous_arcsin.continuousAt.sub continuousAt_id).div
          (continuousAt_id.pow 3) (pow_ne_zero _ (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (d t (lt_trans hx ht.1) ht.2).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact div_nonneg (g_nonneg _ (le_trans hx.le ht.1.le) ht.2) (by positivity)
  have h := mono (show x∈Icc x 1 from ⟨le_rfl,hi⟩) ⟨hi,le_rfl⟩ hi
  simp only [ratio,arcsin_one,one_pow,div_one] at h
  exact (div_le_iff₀ (pow_pos hx _)).mp h

theorem pointwise (x : ℝ) (lo : -1≤x) (hi : x≤1) :
    arcsin x-x ≤ (π/2-1)*|x|^3 := by
  rcases le_total 0 x with pos|neg
  · simpa [abs_of_nonneg pos] using cubic x pos hi
  · have s := Real.sin_le (show 0≤Real.arcsin (-x) from Real.arcsin_nonneg.mpr (by linarith))
    rw [Real.sin_arcsin (by linarith) (by linarith),Real.arcsin_neg] at s
    have p : 0≤π/2-1 := by linarith [Real.two_le_pi]
    have h := mul_nonneg p (pow_nonneg (abs_nonneg x) 3)
    linarith

theorem centered_moment {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → ι → ℝ)
    (w0 : ∀ i, 0≤w i) (box : ∀ i j, -1≤X i j ∧ X i j≤1)
    (center : (∑ i,∑ j,w i*w j*X i j)=0) :
    (2/π)*(∑ i,∑ j,w i*w j*arcsin (X i j)) ≤
       (1-2/π)*(∑ i,∑ j,w i*w j*|X i j|^3) := by
  have h : (∑ i,∑ j,w i*w j*(arcsin (X i j)-X i j)) ≤
      ∑ i,∑ j,w i*w j*((π/2-1)*|X i j|^3) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pointwise _ (box i j).1 (box i j).2) (mul_nonneg (w0 i) (w0 j))
  simp only [mul_sub,Finset.sum_sub_distrib,center,sub_zero] at h
  have rhs : (∑ i,∑ j,w i*w j*((π/2-1)*|X i j|^3))=(π/2-1)*(∑ i,∑ j,w i*w j*|X i j|^3) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
  rw [rhs] at h
  have pos := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2/π by positivity)
  convert pos using 1
  field_simp [Real.pi_ne_zero]
  ring
#print axioms centered_moment
end
end R3Arcsine
