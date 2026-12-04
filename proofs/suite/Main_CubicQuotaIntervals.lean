import Main_CubicTransform
import Main_CubicScalar
open R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I] {A : M I} {a : V I} {t : ℝ}

theorem scaled_thirds (third : QuotaBound A a (1/3) (1/108)) (low : 32/125≤t) (hi : t≤1/3) :
    QuotaBound A a t (163/500*t^3) := by
  have law := scale_quota third (show 0≤3*t by linarith) (show 3*t≤1 by linarith)
  rw [show 3*t*(1/3)=t by ring] at law
  apply quota_mono law
  nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤163/500*t-1/12 by linarith)]

theorem interpolated_thirds (sy : symm A) (cap : capacities a) (third : QuotaBound A a (1/3) (1/108))
    (low : 1/3≤t) (hi : t≤5/13) (deg : energy A a≤t/2) : QuotaBound A a t (163/500*t^3) := by
  have law := scale_quota (complement_quota sy cap third)
    (show 0≤3*(1-t)/2 by linarith) (show 3*(1-t)/2≤1 by linarith)
  have last := complement_quota sy cap law
  rw [show 1-3*(1-t)/2*(1-1/3)=t by ring] at last
  apply quota_mono last
  have coef := mul_nonneg (show 0≤3*t-1 by linarith) (show 0≤t+1 by linarith)
  have estimate := mul_le_mul_of_nonneg_right deg (show 0≤t^2-(1-t)^2/4 by nlinarith only [coef])
  have gap := middle_interval t low hi
  unfold middleGap at gap
  nlinarith only [gap,estimate]

theorem scaled_halves (half : QuotaBound A a (1/2) (1/32)) (low : 5/13≤t) (hi : t≤1/2) :
    QuotaBound A a t (163/500*t^3) := by
  have law := scale_quota half (show 0≤2*t by linarith) (show 2*t≤1 by linarith)
  rw [show 2*t*(1/2)=t by ring] at law
  apply quota_mono law
  nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤163/500*t-1/8 by linarith)]

theorem reverse_half (sy : symm A) (cap : capacities a) {h : ℝ} (half : QuotaBound A a (1/2) h)
    (low : 1/2≤t) (hi : t≤1) :
    QuotaBound A a t ((2*t-1)*energy A a+4*(1-t)^2*h) := by
  have law := scale_quota half (show 0≤2*(1-t) by linarith) (show 2*(1-t)≤1 by linarith)
  have last := complement_quota sy cap law
  rw [show 1-2*(1-t)*(1/2)=t by ring] at last
  apply quota_mono last;apply le_of_eq;ring

theorem upper_quotas (sy : symm A) (cap : capacities a) (low : 1/2≤t) (hi : t≤1)
    (half : QuotaBound A a (1/2) (1/32)) (mantel : energy A a≤1/4)
    (dense : 49/200≤energy A a → QuotaBound A a (1/2) (7/300)) :
    QuotaBound A a t (163/500*t^3) := by
  have pos : 0≤2*t-1 := by linarith
  by_cases small : energy A a≤49/200
  · apply quota_mono (reverse_half sy cap half low hi)
    have gap := lowDensity_interval t low hi
    unfold lowDensityGap at gap
    nlinarith only [gap,mul_le_mul_of_nonneg_left small pos]
  · apply quota_mono (reverse_half sy cap (dense (le_of_not_ge small)) low hi)
    have gap := highDensity_interval t low hi
    unfold highDensityGap at gap
    nlinarith only [gap,mul_le_mul_of_nonneg_left mantel pos]
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.scaled_thirds
#print axioms SparseHalfSuite.CubicLaw.interpolated_thirds
#print axioms SparseHalfSuite.CubicLaw.scaled_halves
#print axioms SparseHalfSuite.CubicLaw.reverse_half
#print axioms SparseHalfSuite.CubicLaw.upper_quotas
