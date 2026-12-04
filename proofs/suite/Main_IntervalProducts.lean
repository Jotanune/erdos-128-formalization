import Main_IntervalScalars
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem affine_bounds {l h z c L H : ℝ} (low : l≤z) (high : z≤h)
    (left : L≤l*c ∧ l*c≤H) (right : L≤h*c ∧ h*c≤H) : L≤z*c ∧ z*c≤H := by
  rcases le_total 0 c with pos|neg
  · exact ⟨left.1.trans (mul_le_mul_of_nonneg_right low pos),(mul_le_mul_of_nonneg_right high pos).trans right.2⟩
  · exact ⟨right.1.trans (mul_le_mul_of_nonpos_right high neg),(mul_le_mul_of_nonpos_right low neg).trans left.2⟩

theorem product {a b : Box} {x y : ℝ} (px : Encloses a x) (py : Encloses b y) : Encloses (a.mul b) (x*y) := by
  let L : ℤ := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let H : ℤ := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have corners (u v : ℤ) (hu : u=a.lo ∨ u=a.hi) (hv : v=b.lo ∨ v=b.hi) :
      (L:ℝ)≤(u:ℝ)*v ∧ (u:ℝ)*v≤(H:ℝ) := by
    have low : L≤u*v := by rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> dsimp only [L] <;> omega
    have hi : u*v≤H := by rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> dsimp only [H] <;> omega
    exact ⟨by exact_mod_cast low,by exact_mod_cast hi⟩
  have side (u : ℤ) (hu : u=a.lo ∨ u=a.hi) : (L:ℝ)≤(u:ℝ)*(y*scale) ∧ (u:ℝ)*(y*scale)≤(H:ℝ) := by
    have l := corners u b.lo hu (Or.inl rfl)
    have h := corners u b.hi hu (Or.inr rfl)
    rw [mul_comm (u:ℝ)] at l h ⊢
    exact affine_bounds py.1 py.2 l h
  have joint := affine_bounds px.1 px.2 (side _ (Or.inl rfl)) (side _ (Or.inr rfl))
  have ip : 0<unitScale := by decide
  have fl := integer_floor L unitScale ip.ne'
  have ce := integer_ceil H unitScale ip.ne'
  simp only [Box.floorRatio,if_neg (not_lt_of_ge ip.le),Box.ceilRatio] at fl ce
  change ((L/unitScale:ℤ):ℝ)≤x*y*scale ∧ x*y*scale≤((-((-H)/unitScale):ℤ):ℝ)
  refine ⟨fl.trans ((div_le_iff₀ scale_pos).mpr ?_),((le_div_iff₀ scale_pos).mpr ?_).trans ce⟩
  · nlinarith only [joint.1]
  · nlinarith only [joint.2]

theorem reciprocal_order {l h : ℝ} (same : 0<l*h) (le : l≤h) : h⁻¹≤l⁻¹ := by
  have hl : l≠0 := by intro z;simp [z] at same
  have hh : h≠0 := by intro z;simp [z] at same
  have gap := div_nonneg (sub_nonneg.mpr le) same.le
  have id : (h-l)/(l*h)=l⁻¹-h⁻¹ := by field_simp
  rw [id] at gap;linarith

theorem reciprocal {a : Box} {x : ℝ} (p : Encloses a x) (guarded : a.avoidZero=true) :
    Encloses a.inv x⁻¹ := by
  have guard : a.hi<0 ∨ 0<a.lo := by simpa [Box.avoidZero] using guarded
  have order : (a.lo:ℝ)≤a.hi := p.1.trans p.2
  have pos : 0<(a.lo:ℝ)*(x*scale) ∧ 0<(x*scale)*(a.hi:ℝ) := by
    rcases guard with h|h
    · have h' : (a.hi:ℝ)<0 := by exact_mod_cast h
      have neg := p.2.trans_lt h'
      exact ⟨mul_pos_of_neg_of_neg (order.trans_lt h') neg,mul_pos_of_neg_of_neg neg h'⟩
    · have h' : 0<(a.lo:ℝ) := by exact_mod_cast h
      have pos := h'.trans_le p.1
      exact ⟨mul_pos h' pos,mul_pos pos (h'.trans_le order)⟩
  have nl : a.lo≠0 := by intro z;have := pos.1;simp [z] at this
  have nh : a.hi≠0 := by intro z;have := pos.2;simp [z] at this
  have fl := integer_floor (unitScale*unitScale) a.hi nh
  have ce := integer_ceil (unitScale*unitScale) a.lo nl
  have sp := scale_pos
  have id : scale^2*(x*scale)⁻¹=x⁻¹*scale := by rw [mul_inv_rev,pow_two,show scale*scale*(scale⁻¹*x⁻¹)=(scale*scale⁻¹)*(x⁻¹*scale) by ring,mul_inv_cancel₀ sp.ne',one_mul]
  have left := mul_le_mul_of_nonneg_left (reciprocal_order pos.2 p.2) (sq_nonneg scale)
  have right := mul_le_mul_of_nonneg_left (reciprocal_order pos.1 p.1) (sq_nonneg scale)
  rw [id] at left right
  have conv (a : ℤ) : ((unitScale*unitScale:ℤ):ℝ)/(a:ℝ)=scale^2*(a:ℝ)⁻¹ := by simp [scale,pow_two,div_eq_mul_inv]
  rw [conv] at fl ce
  exact ⟨fl.trans left,right.trans ce⟩

theorem quotient {a b : Box} {x y : ℝ} (p : Encloses a x) (q : Encloses b y) (guarded : b.avoidZero=true) :
    Encloses (a.div b) (x/y) := by simpa only [Box.div,div_eq_mul_inv] using product p (reciprocal q guarded)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.affine_bounds
#print axioms SparseHalfSuite.ReplayBounds.product
#print axioms SparseHalfSuite.ReplayBounds.reciprocal_order
#print axioms SparseHalfSuite.ReplayBounds.reciprocal
#print axioms SparseHalfSuite.ReplayBounds.quotient
