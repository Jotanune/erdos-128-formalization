import Main_IntervalPivot
open SpectralReplay Finset
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def integerCharge (F d : Vec) (i : ℕ) :=
  let a := (SpectralReplay.get F i).mag
  Box.ceilRatio (a*a*unitScale) (SpectralReplay.get d i).lo

def residualBill (F d : Vec) (n : ℕ) := (List.range n).foldl (fun t i=>t+integerCharge F d i) 0

theorem residual_charge (f d : Box) (x v : ℝ) (fx : Encloses f x) (dv : Encloses d v) (strict : 0<d.lo) :
    x^2/v*scale^2≤(Box.ceilRatio (f.mag*f.mag*unitScale) d.lo:ℝ) := by
  have lower : (0:ℝ)<d.lo := by exact_mod_cast strict
  have scaled := lower.trans_le dv.1
  have vp := pos_of_mul_pos_left scaled scale_pos.le
  have mag := magnitude fx
  have abs0 := mul_nonneg (abs_nonneg x) scale_pos.le
  have sq := mul_self_le_mul_self abs0 mag
  have e : (|x| * scale)*(|x| * scale)=x^2*scale^2 := by rw [←pow_two,mul_pow,sq_abs]
  have bound : x^2*scale^2≤(f.mag:ℝ)^2 := by nlinarith only [sq,e]
  have ceil := integer_ceil (f.mag*f.mag*unitScale) d.lo strict.ne'
  push_cast at ceil
  refine le_trans ?_ ceil
  change _≤((f.mag:ℝ)*(f.mag:ℝ)*scale)/(d.lo:ℝ)
  rw [le_div_iff₀ lower]
  have comp := mul_le_mul_of_nonneg_left dv.1 (div_nonneg (sq_nonneg x) vp.le)
  calc
    x^2/v*scale^2*(d.lo:ℝ) = (x^2/v*(d.lo:ℝ))*scale^2 := by ring
    _ ≤ (x^2/v*(v*scale))*scale^2 := mul_le_mul_of_nonneg_right comp (sq_nonneg _)
    _ = x^2*scale^2*scale := by field_simp;ring
    _ ≤ (f.mag:ℝ)*(f.mag:ℝ)*scale := by simpa [pow_two] using mul_le_mul_of_nonneg_right bound scale_pos.le

theorem residual_fold (F d : Vec) (n : ℕ) (x v : ℕ→ℝ)
    (fx : ∀ i<n,Encloses (SpectralReplay.get F i) (x i)) (dv : ∀ i<n,Encloses (SpectralReplay.get d i) (v i))
    (strict : ∀ i<n,0<(SpectralReplay.get d i).lo) :
    (∑ i∈range n,(x i)^2/v i)*scale^2≤(residualBill F d n:ℝ) := by
  have fold (s : List ℕ) (a : ℤ) : s.foldl (fun t i=>t+integerCharge F d i) a=a+(s.map (integerCharge F d)).sum := by
    induction s generalizing a with
    | nil=>simp
    | cons k s ih=>simp [ih,add_assoc]
  have accum : ∀ k,(List.map (integerCharge F d) (List.range k)).sum=∑ i∈range k,integerCharge F d i := by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>simp [List.range_succ,ih,sum_range_succ]
  rw [residualBill,fold,zero_add,accum,Int.cast_sum,sum_mul]
  exact sum_le_sum fun i hi=>residual_charge _ _ _ _ (fx i (mem_range.mp hi)) (dv i (mem_range.mp hi)) (strict i (mem_range.mp hi))

theorem root_nonnegative (N : ℤ) (lo hi fuel : ℕ) : 0≤rootBound N lo hi fuel := by
  induction fuel generalizing lo hi with
  | zero=>exact Int.natCast_nonneg _
  | succ k ih=>simp only [rootBound];split <;> exact ih _ _

theorem residual_radius (N α lam : ℤ) (sq : ℝ) (non : 0≤sq) (sumBound : sq*scale^2≤(N:ℝ))
    (gap : lam<α) (rootCheck : N≤rootBound N 0 1024 11*rootBound N 0 1024 11) :
    Real.sqrt sq/(((α:ℝ)-lam)/scale)≤(Box.ceilRatio (rootBound N 0 1024 11*unitScale) (α-lam):ℝ)/scale := by
  let r := rootBound N 0 1024 11
  have rn : (0:ℝ)≤r := by exact_mod_cast root_nonnegative N 0 1024 11
  have powBound : (N:ℝ)≤(r:ℝ)*r := by exact_mod_cast rootCheck
  have side : Real.sqrt sq*scale≤(r:ℝ) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) scale_pos.le) rn).mp
    rw [mul_pow,Real.sq_sqrt non];exact sumBound.trans (by simpa only [pow_two] using powBound)
  have gp : (0:ℝ)<(α:ℝ)-lam := sub_pos.mpr (by exact_mod_cast gap)
  have pay := integer_ceil (r*unitScale) (α-lam) (by omega)
  push_cast at pay
  change (r:ℝ)*scale/((α:ℝ)-lam)≤_ at pay
  apply (le_div_iff₀ scale_pos).mpr
  calc
    Real.sqrt sq/(((α:ℝ)-lam)/scale)*scale=(Real.sqrt sq*scale)*scale/((α:ℝ)-lam) := by field_simp [scale_pos.ne',gp.ne']
    _ ≤ (r:ℝ)*scale/((α:ℝ)-lam) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right side scale_pos.le) gp.le
    _ ≤ _ := pay
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.residual_charge
#print axioms SparseHalfSuite.ReplayBounds.residual_fold
#print axioms SparseHalfSuite.ReplayBounds.root_nonnegative
#print axioms SparseHalfSuite.ReplayBounds.residual_radius

