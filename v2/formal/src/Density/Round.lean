import Density.Adaptive

/-! Directed integral rounding at an individual draw. The positive denominator and the nonnegative weight may be chosen separately for every row. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


structure Scale where
  u : ℕ
  n : ℕ

def Scale.raise (a : Scale) (x : ℤ) := -((-((a.u:ℤ)*x))/(a.n:ℤ))

theorem Scale.upper {a : Scale} (h : 0 < a.n) (x : ℤ) :
    (a.u:ℝ)/(a.n:ℝ)*(x:ℝ) ≤ (a.raise x:ℝ) := by
  have hn : (0:ℤ) < a.n := by exact_mod_cast h
  have hi := Int.ediv_mul_le (-((a.u:ℤ)*x)) hn.ne'
  have hu : (a.u:ℤ)*x ≤ a.raise x*(a.n:ℤ) := by
    unfold raise
    rw [neg_mul]
    exact (le_neg.mpr hi)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by exact_mod_cast h : (0:ℝ)<a.n)).mpr (by exact_mod_cast hu)

theorem Scale.paid {I : Type*} [Fintype I] {m : I → ℝ} (hm : Normalized m)
    {a : Scale} (h : 0 < a.n) {x : I → ℤ}
    (hx : 0 ≤ lawMean m (fun i=>(x i:ℝ))) :
    0 ≤ lawMean m (fun i=>(a.raise (x i):ℝ)) := by
  refine le_trans (mul_nonneg (by positivity : 0 ≤ (a.u:ℝ)/(a.n:ℝ)) hx) ?_
  rw [←lawMean_smul]
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (upper h (x i)) (hm.1 i)

theorem mean_rescale {I : Type*} [Fintype I] {m f : I → ℝ} {a : ℝ} {x : I → ℤ}
    (ha : 0 ≤ a) (hf : 0 ≤ lawMean m f) (he : ∀ i,(x i:ℝ)=a*f i) :
    0 ≤ lawMean m (fun i=>(x i:ℝ)) := by
  simp only [he,lawMean_smul]
  exact mul_nonneg ha hf

end L128.Density
#print axioms L128.Density.Scale.upper
#print axioms L128.Density.Scale.paid
