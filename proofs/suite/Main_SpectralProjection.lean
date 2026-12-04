import Main_SpectralSeparation
import Main_IntervalResidual
open Finset R3Spectral SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- Coordinate enclosure for the projection on the unique low eigenmode.  The normalization
is the inverse-degree inner product used by the finite verifier. -/
theorem projection_error {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (V : I→J→ℝ) (d : I→ℝ) (d0 : ∀ i,0<d i) (d1 : ∀ i,d i≤1)
    (iso : ∀ b : J→ℝ,(∑ i,(∑ j,V i j*b j)^2/d i)=∑ j,(b j)^2)
    (ev a : J→ℝ) (k : J) {α trial S : ℝ} (gap : trial<α) (sep : ∀ j,j≠k → α≤ev j)
    (res : (∑ j,((ev j-trial)*a j)^2)≤S) (i : I) :
    |(∑ j,V i j*a j)-V i k*a k|≤Real.sqrt S/(α-trial) := by
  let b j := if j=k then 0 else a j
  let err i := ∑ j,V i j*b j
  have point j : V i j*a j=V i j*b j+(if j=k then V i k*a k else 0) := by by_cases h : j=k <;> simp [h,b]
  have proj : (∑ j,V i j*a j)-V i k*a k=err i := by
    rw [sum_congr (s₁:=univ) rfl (fun j _=>point j),sum_add_distrib];simp [err]
  have tail := complement_norm ev a k gap sep res
  have abs : (∑ j,if j=k then 0 else (a j)^2)=∑ j,(b j)^2 := by
    apply sum_congr rfl;intro j _;by_cases eq : j=k <;> simp [b,eq]
  rw [abs,←iso b] at tail
  have each := single_le_sum (s:=univ) (f:=fun h=>(err h)^2/d h) (fun h _=>div_nonneg (sq_nonneg _) (d0 h).le) (mem_univ i)
  have pay : (err i)^2≤(err i)^2/d i := (le_div_iff₀ (d0 i)).mpr (by simpa using mul_le_mul_of_nonneg_left (d1 i) (sq_nonneg (err i)))
  have bound := (mul_le_mul_of_nonneg_right (pay.trans each) (sq_nonneg (α-trial))).trans tail
  have high : 0≤S := (mul_nonneg (sq_nonneg (err i)) (sq_nonneg (α-trial))).trans bound
  rw [proj,le_div_iff₀ (sub_pos.mpr gap)]
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr gap.le)) (Real.sqrt_nonneg _)).mp
  rwa [mul_pow,sq_abs,Real.sq_sqrt high]

theorem padded_box (v : Box) {x y : ℝ} (err : ℤ) (inside : Encloses v x)
    (delta : |x-y|≤(err:ℝ)/scale) : Encloses (⟨v.lo-err,v.hi+err⟩ : Box) y := by
  have low := mul_le_mul_of_nonneg_right (abs_le.mp delta).1 scale_pos.le
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp delta).2 scale_pos.le
  rw [sub_mul,div_mul_cancel₀ _ scale_pos.ne'] at hi
  rw [sub_mul,neg_mul,div_mul_cancel₀ _ scale_pos.ne'] at low
  change ((v.lo-err:ℤ):ℝ)≤y*scale ∧ y*scale≤((v.hi+err:ℤ):ℝ)
  push_cast;exact ⟨by linarith only [inside.1,hi],by linarith only [inside.2,low]⟩

/-- A nonzero certified coordinate rules out the zero projection. -/
theorem surviving_coordinate {I : Type} (x y : I→ℝ) (r : ℝ) (dist : ∀ i,|x i-y i|≤r)
    (witness : ∃ i,r < |x i|) : y≠0 := by
  intro zero;obtain ⟨i,hi⟩ := witness
  have h := dist i;simp [zero] at h;exact (not_lt_of_ge h) hi
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.projection_error
#print axioms SparseHalfSuite.ReplayBounds.padded_box
#print axioms SparseHalfSuite.ReplayBounds.surviving_coordinate

