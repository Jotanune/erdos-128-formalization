import Main_ForestNeighbourOuter
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Scalar contradiction used at a marked-neighbourhood leaf. The chosen upper
root is accepted either above the entire mass range or on the increasing part
of the quadratic. All comparisons are relative to the same reference. -/
theorem neighbour_budget_impossible {n J q μ D gap den h k r s p t C : ℝ}
    (n0 : 0≤n) (nq : n≤q) (j0 : 0≤J) (q0 : 0≤q) (k0 : 0≤k)
    (quadratic : (4+k)*n^2+(4*(r-q)-(s-2*k*p))*n≤r*(s-r))
    (tariff : h*J≤r*(h/2-t)+C*n-k*n^2)
    (choice : μ-q*D≤J/den ∨ gap≤q*(J/den))
    {a b N v c H d m Q U g : ℝ}
    (al : a≤4*(r-q)-(s-2*k*p)) (bu : r*(s-r)≤b)
    (rl : q≤N ∨ (0≤8*N+a ∧ b≤4*N^2+a*N))
    (vu : r*(h/2-t)≤v) (cu : C≤c)
    (hl : 0<H) (hle : H≤h) (dl : 0<d) (dle : d≤den)
    (ml : m≤μ) (qu : q≤Q) (uu : D≤U) (u0 : 0≤U) (gl : g≤gap)
    (strict₁ : (v+max 0 c*N)/H/d<m-Q*U)
    (strict₂ : Q*((v+max 0 c*N)/H/d)<g) : False := by
  have quad : 4*n^2+a*n≤b := by
    nlinarith only [quadratic,bu,mul_le_mul_of_nonneg_right al n0,mul_nonneg k0 (sq_nonneg n)]
  have nn : n≤N := by
    rcases rl with hn|⟨der,atN⟩
    · exact nq.trans hn
    · by_contra! less
      have pos := mul_pos (sub_pos.mpr less) (show 0<4*n+4*N+a by linarith only [less,der])
      nlinarith only [quad,atN,pos]
  have pay := mul_le_mul (cu.trans (le_max_right 0 c)) nn n0 (le_max_left 0 c)
  have bound : H*J≤v+max 0 c*N := by
    nlinarith only [mul_le_mul_of_nonneg_right hle j0,tariff,vu,pay,mul_nonneg k0 (sq_nonneg n)]
  have jc : J≤(v+max 0 c*N)/H := (le_div_iff₀ hl).mpr (by linarith only [bound])
  have ratio := div_le_div₀ (j0.trans jc) jc dl dle
  have qRatio := mul_le_mul qu ratio (div_nonneg j0 (dl.le.trans dle)) (q0.trans qu)
  have product := (mul_le_mul_of_nonneg_left uu q0).trans (mul_le_mul_of_nonneg_right qu u0)
  rcases choice with h₁|h₂
  · linarith only [h₁,ratio,strict₁,ml,product]
  · linarith only [h₂,qRatio,strict₂,gl]

theorem neighbour_quadratic_impossible {n k c r a b : ℝ} (n0 : 0≤n) (k0 : 0≤k)
    (quad : (4+k)*n^2+c*n≤r) (low : a≤c) (high : r≤b)
    (gap : (0≤a ∧ b<0) ∨ b< -(a^2)/16) : False := by
  have bound : 4*n^2+a*n≤b := by
    nlinarith only [quad,high,mul_le_mul_of_nonneg_right low n0,mul_nonneg k0 (sq_nonneg n)]
  rcases gap with ⟨a0,bn⟩|neg
  · nlinarith only [bound,bn,sq_nonneg n,mul_nonneg a0 n0]
  · nlinarith only [bound,neg,sq_nonneg (8*n+a)]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.neighbour_budget_impossible
#print axioms SparseHalfSuite.Cuts.neighbour_quadratic_impossible
