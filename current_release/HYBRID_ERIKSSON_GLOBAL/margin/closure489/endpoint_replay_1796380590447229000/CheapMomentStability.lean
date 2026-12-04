import Main_SiteMoments
open Finset
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

/-- Quantitative version of the strict first-moment test. Z may be
e−d²+rd; the two pointwise bounds follow from the physical purchases. -/
theorem moment_budget (w d Z : I→ℝ) (q r g σ : ℝ) (wt : ∀ i,0≤w i)
    (norm : ∑ i,w i=1) (mean : ∑ i,w i*d i=r) (moment : ∑ i,w i*Z i=r^2)
    (zero : 0≤σ) (d0 : ∀ i,0≤d i)
    (low : ∀ i,d i≤q → Z i≤r^2-g)
    (high : ∀ i,q<d i → Z i≤r^2+d i*σ-(d i-r)^2) :
    (∑ i,w i*(if d i≤q then g else (d i-r)^2))≤r*σ := by
  classical
  have bound (i : I) :
      Z i+(if d i≤q then g else (d i-r)^2)≤r^2+d i*σ := by
    by_cases h : d i≤q
    · simp only [if_pos h]
      linarith only [low i h,mul_nonneg (d0 i) zero]
    · simp only [if_neg h]
      linarith only [high i (lt_of_not_ge h)]
  have sum := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (bound i) (wt i))
  simp only [mul_add,sum_add_distrib,←mul_assoc,←sum_mul,moment,mean,norm,one_mul] at sum
  linarith only [sum]

theorem low_gap {μ T M : ℝ} (t0 : 0≤T) (cap : μ≤M)
    (mon : 0≤1+3*(4*T)-2*(3+4*(4*T))*M) (g : ℝ)
    (delta : g*(1+4*T)≤(3+4*(4*T))*M^2-(1+3*(4*T))*M+4*T) :
    μ-4*T+(4*T+μ)^2/(1+4*T)≤(2*μ)^2-g := by
  let k := 4*T
  have hp : 0<1+4*T := by linarith
  have neg := mul_nonneg (show 0≤M-μ by linarith only [cap])
    (show 0≤1+3*(4*T)-(3+4*(4*T))*(M+μ) by
      have aux:=mul_nonneg (show 0≤3+4*(4*T) by linarith only [t0]) (sub_nonneg.mpr cap)
      linarith only [mon,aux])
  have tg := (div_le_iff₀ hp).mpr (show (4*T+μ)^2≤((2*μ)^2-g-μ+4*T)*(1+4*T) by
    nlinarith only [delta,neg])
  linarith only [tg]

theorem cube_identity (x : ℝ) :
  3/125-x*(1/25+x*(1/2-x)/2)=(x-2/5)^2*(x/2+3/20) := by ring

end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.moment_budget
#print axioms CheapCutTwoRoots.low_gap

