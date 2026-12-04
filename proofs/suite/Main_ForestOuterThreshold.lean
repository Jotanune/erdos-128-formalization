import Main_ForestOuterTable
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Adding the threshold back to the affine shore interpolation makes
both endpoint functions increasing, even where the upper cap changes. -/
theorem corner_cost_mono (b : OuterRecord) {t u : ℚ} (le : t≤u)
    (lo : 0≤b.zl) (hi : b.zh≤1) (order : b.zl≤b.zh) : b.cost t≤b.cost u := by
  have low : b.lowJ t≤b.lowJ u:=by
    unfold OuterRecord.lowJ
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have other : t+b.other t≤u+b.other u:=by
    have ident (T : ℚ) : T+b.other T=min (2/47+T) (2/47+qEnvelope b.xh):=by
      unfold OuterRecord.other;rw [min_def,min_def];split_ifs <;> linarith
    rw [ident,ident];exact min_le_min_right _ (by linarith)
  have interp (z : ℚ) (z0 : 0≤z) (z1 : z≤1) :
      t+((1-z)*b.lowJ t+z*b.other t)≤u+((1-z)*b.lowJ u+z*b.other u):=by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add le low) (sub_nonneg.mpr z1),mul_le_mul_of_nonneg_left other z0]
  have lowz:=interp _ lo (order.trans hi)
  have highz:=interp _ (lo.trans order) hi
  unfold OuterRecord.cost
  apply max_le_max_left
  apply sub_le_sub_right
  unfold OuterRecord.corner
  rw [←min_add_add_left,←min_add_add_left]
  exact min_le_min lowz highz

theorem outer_test_mono (b : OuterRecord) {t u : ℚ} (le : t≤u) (order : b.zl≤b.zh)
    (checked : b.excludes t=true) : b.excludes u=true := by
  obtain ⟨tp,x0,x3,z0,z3,i3,l0,guard⟩:=of_decide_eq_true checked
  have cost:=corner_cost_mono b le z0 z3 order
  have jlo : b.lowJ t≤b.lowJ u:=by
    unfold OuterRecord.lowJ;exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have jhi : b.highJ u≤b.highJ t:=by
    unfold OuterRecord.highJ;exact min_le_min_left _ (by linarith)
  have price : b.price u≤b.price t:=by
    unfold OuterRecord.price;split_ifs <;> norm_num
    linarith
  apply decide_eq_true
  refine ⟨tp.trans le,x0,x3,z0,z3,i3,l0,?_⟩
  rcases guard with h|h|h
  · exact Or.inl (jhi.trans_lt (h.trans_le jlo))
  · exact Or.inr (Or.inl (h.trans_le cost))
  · exact Or.inr (Or.inr (price.trans_lt (h.trans_le (add_le_add_right cost _))))
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.corner_cost_mono
#print axioms SparseHalfSuite.Cuts.outer_test_mono
