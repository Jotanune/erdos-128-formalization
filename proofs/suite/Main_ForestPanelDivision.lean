import Main_ForestCellGrid
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Upper endpoint for division by a positive interval. A negative numerator
requires the larger endpoint of the denominator interval. -/
def quotientRoof (v lo hi : ℝ):=if 0≤v then v/lo else v/hi

theorem quotient_roof {x v s lo hi : ℝ} (numerator : x≤v) (pos : 0<lo) (lower : lo≤s) (upper : s≤hi) :
    x/s≤quotientRoof v lo hi := by
  apply (div_le_div_of_nonneg_right numerator (pos.trans_le lower).le).trans
  unfold quotientRoof;split
  · next nn=>exact div_le_div₀ nn le_rfl pos lower
  · next neg=>
    apply (div_le_div_iff₀ (pos.trans_le lower) ((pos.trans_le lower).trans_le upper)).mpr
    exact mul_le_mul_of_nonpos_left upper (le_of_not_ge neg)

theorem signed_panel_bound (z : CutAmounts) {m m₀ d qmax slo shi sigma : ℝ}
    (m0 : 0≤m₀) (m1 : m₀≤m) (q0 : 0≤z.q) (q1 : z.q≤qmax) (gap : qmax<d) (rest : d≤z.rest)
    (sp : 0<slo) (sl : slo≤z.s) (sh : z.s≤shi) (sig : z.s-z.r≤sigma) :
    z.q<z.rest ∧ z.top m≤quotientRoof (sigma-2*(1-qmax/d)*m₀) slo shi := by
  have dp : 0<d:=(q0.trans q1).trans_lt gap
  have ratio : z.q/z.rest≤qmax/d:=div_le_div₀ (q0.trans q1) q1 dp rest
  have coeff : 0≤1-qmax/d:=sub_nonneg.mpr (div_le_one_of_le₀ gap.le dp.le)
  have discount:=mul_le_mul (sub_le_sub_left ratio 1) m1 m0 (coeff.trans (sub_le_sub_left ratio 1))
  refine ⟨q1.trans_lt (gap.trans_le rest),quotient_roof (by linarith only [sig,discount]) sp sl sh⟩

theorem equal_panel_cover {n : ℕ} (np : 0<n) {J m : ℝ} (mn : 0≤m) (bound : m≤J) :
    ∃ k : Fin n,J*(k.val:ℝ)/n≤m ∧ m≤J*((k.val:ℝ)+1)/n := by
  let test (k : ℕ):Prop:=m≤J*((k:ℝ)+1)/n
  have den : (n:ℝ)≠0:=by exact_mod_cast np.ne'
  have w : test (n-1):=by
    have e : ((n-1:ℕ):ℝ)+1=n:=by exact_mod_cast Nat.sub_add_cancel np
    dsimp only [test];rw [e,mul_div_cancel_right₀ _ den];exact bound
  let k:=Nat.find (show ∃ i,test i from ⟨_,w⟩)
  have least : k≤n-1:=Nat.find_min' _ w
  have upper : test k:=Nat.find_spec _
  have small : k<n:=by omega
  refine ⟨⟨k,small⟩,?_,upper⟩
  by_cases zero : k=0
  · simp [zero,mn]
  · have less : k-1<k:=by omega
    have no : ¬test (k-1):=Nat.find_min _ less
    have eq : ((k-1:ℕ):ℝ)+1=k:=by exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)
    dsimp only [test] at no;rw [eq] at no;exact (lt_of_not_ge no).le
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.quotient_roof
#print axioms SparseHalfSuite.Cuts.signed_panel_bound
#print axioms SparseHalfSuite.Cuts.equal_panel_cover
