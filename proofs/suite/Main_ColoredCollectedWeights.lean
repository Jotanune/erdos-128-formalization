import Main_ColoredUpwardRounding
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {R S K : Type} [Fintype R] [Fintype S] [Fintype K]

def rowBill (c : V R) (a : R→V S) (v : S→V K) (r : R) (k : K):=c r+∑ s,a r s*v s k
def collected (p : V R) (a : R→V S) (s : S):=∑ r,p r*a r s

omit [Fintype K] in
theorem collect_signed (p c : V R) (a : R→V S) (v : S→V K) (k : K) :
    (∑ r,p r*rowBill c a v r k)=(∑ r,p r*c r)+∑ s,collected p a s*v s k:=by
  simp only [rowBill,mul_add,mul_sum,sum_add_distrib,collected,sum_mul]
  congr 1;rw [sum_comm]
  apply sum_congr rfl;intro s _
  apply sum_congr rfl;intro r _;ring

/-- Each rounded coordinate is charged once after collecting all like
terms; coefficients within a verified purchase may have either sign. -/
theorem collected_rounding (p c : V R) (a : R→V S) (v : S→V K) (π : V K)
    (weights : ∀ r,0≤p r) (valid : ∀ r,0≤average π (rowBill c a v r))
    (N : S→K→ℤ) (D : S→ℤ) (den : ∀ s,0<D s) (scale n₀ d₀ : ℤ)
    (sp : 0<scale) (dc : 0<d₀)
    (constant : (∑ r,p r*c r)=(n₀:ℝ)/(d₀:ℝ))
    (terms : ∀ s k,collected p a s*v s k=(N s k:ℝ)/(D s:ℝ)) (nn : ∀ k,0≤π k) :
    0≤average π (fun k=>((ceilQuot (scale*n₀) d₀:ℤ)+↑(∑ s,ceilQuot (scale*N s k) (D s)):ℝ)/scale) := by
  let rounded (k : K):ℝ:=((ceilQuot (scale*n₀) d₀:ℤ)+↑(∑ s,ceilQuot (scale*N s k) (D s)):ℝ)/scale
  have pos : (0:ℝ)<scale:=by exact_mod_cast sp
  have cb : (n₀:ℝ)/d₀≤(ceilQuot (scale*n₀) d₀:ℝ)/scale:=by
    apply (le_div_iff₀ pos).mpr
    apply le_trans _ (upward_quotient (scale*n₀) d₀ dc)
    push_cast;apply le_of_eq;ring
  have upper k:(∑ r,p r*rowBill c a v r k)≤rounded k:=by
    rw [collect_signed,constant];simp_rw [terms]
    have sb:=upward_sum (fun s=>N s k) D den sp
    unfold rounded
    push_cast
    rw [add_div]
    exact add_le_add cb (by simpa only [Int.cast_sum] using sb)
  have pay : 0≤average π (fun k=>∑ r,p r*rowBill c a v r k):=by
    simp only [avg_sum,avg_scale]
    exact sum_nonneg (fun r _=>mul_nonneg (weights r) (valid r))
  exact pay.trans (sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_left (upper k) (nn k)))
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.collect_signed
#print axioms SparseHalfSuite.ColoredCuts.collected_rounding
