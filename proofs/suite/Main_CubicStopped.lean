import Main_CubicClones
import Main_CubicQuotaIntervals
import Main_CubicDenseHalf
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem stopped_quota (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    (bisection : DiscreteParts 2 (1/16)) (trisection : DiscreteParts 3 (1/36))
    {t : ℝ} (tp : 0<t) (top : t≤1)
    (stop : t<1/2 → ∀ i,0<a i → row A a i≤t) : QuotaBound A a t (163/500*t^3) := by
  classical
  have half : QuotaBound A a (1/2) (1/32) := by
    convert parts_quota (by decide : 0<2) (weighted_parts A tf a law (by decide : 0<2) bisection) using 1;norm_num
  by_cases upper : 1/2≤t
  · have m := Deletion.mantel_weighted A tf a law.1;rw [law.2] at m
    exact upper_quotas tf.symmetry law upper top half (by linarith only [m]) (dense_half A tf a law)
  have cap := stop (lt_of_not_ge upper)
  have der : 2*energy A a=average a (row A a) := by change 2*((∑ i,a i*row A a i)/2)=_;ring_nf;rfl
  have deg : energy A a≤t/2 := by linarith only [der,average_cap a law (row A a) t cap]
  by_cases small : t≤32/125
  · by_cases premium : 13*t/20≤average a (row A a)
    · have h := short_centered_cost A tf a law tp small cap premium
      exact ⟨I,inferInstance,a,_,h⟩
    · apply quota_mono (proportional_quota A a law tp.le top)
      have bound := mul_le_mul_of_nonneg_left (show energy A a≤13*t/40 by linarith only [der,lt_of_not_ge premium]) (sq_nonneg t)
      nlinarith only [bound,pow_nonneg tp.le 3]
  by_cases moderate : 5/13≤t
  · exact scaled_halves half moderate (le_of_not_ge upper)
  have third : QuotaBound A a (1/3) (1/108) := by
    convert parts_quota (by decide : 0<3) (weighted_parts A tf a law (by decide : 0<3) trisection) using 1;norm_num
  by_cases short : t≤1/3
  · exact scaled_thirds third (le_of_not_ge small) short
  · exact interpolated_thirds tf.symmetry law third (le_of_not_ge short) (le_of_not_ge moderate) deg
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.stopped_quota
