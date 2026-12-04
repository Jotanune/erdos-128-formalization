import AnchorRange239

open scoped BigOperators
namespace S4PQuartets
variable {ι : Type*} [Fintype ι]

theorem fresh_product (w g z : ι → ℝ) (hg : 0 ≤ ∑ i,w i*g i)
    (hz : 0 ≤ ∑ i,w i*z i) :
    0 ≤ ∑ i,∑ j,(w i*w j)*(g i*z j) := by
  calc
    0 ≤ (∑ i,w i*g i)*(∑ j,w j*z j) := mul_nonneg hg hz
    _ = ∑ i,∑ j,(w i*w j)*(g i*z j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem upper_price (m rho p2 lam u s2 s3 p4 c4 G K : ℝ)
    (mass : m=6*rho-3*rho^2-24*s2+12*s3+36*p4-18*c4)
    (matching : p2/3=rho^2-4*p4+2*c4)
    (cod : G=s2-s3-2*p4+c4-(rho-2*s2)/3+(1-rho)/36)
    (deg : K=s3-2*u*s2+u^2*rho)
    (gn : 0≤G) (kn : 0≤K) (lm : 12≤lam) (align : lam*(1+4/6-2*u)=24-24*u) :
    0 ≤ lam/36+(6-lam*(1/3+1/36)+(lam-12)*u^2)*rho+
      ((18-lam)/2-3)*rho^2 - m - ((18-lam)/2)*p2/3 := by
  have pos := add_nonneg (mul_nonneg (show 0≤lam by linarith) gn)
    (mul_nonneg (show 0≤lam-12 by linarith) kn)
  rw [cod,deg] at pos
  rw [mass]
  have mm : p2=3*(rho^2-4*p4+2*c4) := by linarith only [matching]
  rw [mm]
  nlinarith only [pos, congrArg (fun z : ℝ => z*s2) align]

theorem cut_price (p1 p4 bill floor rho : ℝ) (exact_count : p1+p4=12*bill)
    (physical : floor*(1-rho)≤bill) : 0 ≤ p1+p4-12*floor*(1-rho) := by
  nlinarith only [exact_count, physical]
end S4PQuartets
#print axioms S4PQuartets.fresh_product
#print axioms S4PQuartets.upper_price
