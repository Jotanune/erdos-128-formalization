import Main_DensityBernstein
namespace SparseHalfSuite.DensityWindow
noncomputable section
namespace Box5
def r0 (v : ℝ) : ℝ := (9417/62500000)*(1-v)^2 + (12759/62500000)*v*(1-v) + (2171/31250000)*v^2
def r1 (v : ℝ) : ℝ := (22433/62500000)*(1-v)^2 + (25691/62500000)*v*(1-v) + (751/7812500)*v^2
def r2 (v : ℝ) : ℝ := (18607/62500000)*(1-v)^2 + (17589/62500000)*v*(1-v) + (741/31250000)*v^2
def r3 (v : ℝ) : ℝ := (231/2500000)*(1-v)^2 + (201/2500000)*v*(1-v)
def excess (u v : ℝ) : ℝ := r0 v*(1-u)^3 + r1 v*u*(1-u)^2 + r2 v*u^2*(1-u) + r3 v*u^3
theorem identity (u v : ℝ) : A0 ((17/50)+((1/25))*u) ((13/100)+((1/100))*v) (cap false ((13/100)+((1/100))*v)) = (207/62500000)+excess u v := by
  unfold A0 H B T S cap excess r0 r1 r2 r3
  simp only [if_true, Bool.false_eq_true, if_false]
  ring
theorem positive {x p : ℝ} (xl : (17/50)≤x) (xh : x≤(19/50)) (pl : (13/100)≤p) (ph : p≤(7/50)) : 0 < A0 x p (cap false p) := by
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
end Box5
end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.Box5.identity
#print axioms SparseHalfSuite.DensityWindow.Box5.positive
