import Main_DensityBernstein
namespace SparseHalfSuite.DensityWindow
noncomputable section
namespace Box6
def r0 (v : ℝ) : ℝ := (71503/750000000)*(1-v)^2 + (32353/375000000)*v*(1-v) + (2203/750000000)*v^2
def r1 (v : ℝ) : ℝ := (70221/250000000)*(1-v)^2 + (3887/15625000)*v*(1-v) + (721/250000000)*v^2
def r2 (v : ℝ) : ℝ := (2783/10000000)*(1-v)^2 + (2443/10000000)*v*(1-v)
def r3 (v : ℝ) : ℝ := (139199/1500000000)*(1-v)^2 + (3839/46875000)*v*(1-v) + (149/1500000000)*v^2
def excess (u v : ℝ) : ℝ := r0 v*(1-u)^3 + r1 v*u*(1-u)^2 + r2 v*u^2*(1-u) + r3 v*u^3
theorem identity (u v : ℝ) : A0 ((19/50)+((1/100))*u) ((13/100)+((1/100))*v) (cap false ((13/100)+((1/100))*v)) = (281/750000000)+excess u v := by
  unfold A0 H B T S cap excess r0 r1 r2 r3
  simp only [if_true, Bool.false_eq_true, if_false]
  ring
theorem positive {x p : ℝ} (xl : (19/50)≤x) (xh : x≤(39/100)) (pl : (13/100)≤p) (ph : p≤(7/50)) : 0 < A0 x p (cap false p) := by
  obtain ⟨u,ul,uh,xu⟩:=affine_coordinate (by norm_num) xl xh
  obtain ⟨v,vl,vh,pv⟩:=affine_coordinate (by norm_num) pl ph
  rw [xu,pv]
  norm_num only at *
  have hu : 0≤1-u:=sub_nonneg.mpr uh
  have hv : 0≤1-v:=sub_nonneg.mpr vh
  have e : 0≤excess u v := by
    unfold excess r0 r1 r2 r3
    positivity
  have h:=identity u v
  norm_num only at h
  nlinarith only [h,e]
end Box6
end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.Box6.identity
#print axioms SparseHalfSuite.DensityWindow.Box6.positive
