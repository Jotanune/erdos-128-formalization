import Main_DensityBernstein
namespace SparseHalfSuite.DensityWindow
noncomputable section
namespace Box0
def r0 (v : ℝ) : ℝ := (255733/1250000000)*(1-v)^2 + (81042589/310750000000)*v*(1-v) + (6110793251/96565562500000)*v^2
def r1 (v : ℝ) : ℝ := (1098933/2000000000)*(1-v)^2 + (396067413/621500000000)*v*(1-v) + (20928055083/193131125000000)*v^2
def r2 (v : ℝ) : ℝ := (625671/1250000000)*(1-v)^2 + (653139297/1243000000000)*v*(1-v) + (8653805469/193131125000000)*v^2
def r3 (v : ℝ) : ℝ := (1568987/10000000000)*(1-v)^2 + (188262439/1243000000000)*v*(1-v) + (748822981/772524500000000)*v^2
def excess (u v : ℝ) : ℝ := r0 v*(1-u)^3 + r1 v*u*(1-u)^2 + r2 v*u^2*(1-u) + r3 v*u^3
theorem identity (u v : ℝ) : A0 ((17/50)+((3/100))*u) ((1243/10000)+((57/10000))*v) (cap true ((1243/10000)+((57/10000))*v)) = (1/100000)+excess u v := by
  unfold A0 H B T S cap excess r0 r1 r2 r3
  simp only [if_true, Bool.false_eq_true, if_false]
  ring
theorem positive {x p : ℝ} (xl : (17/50)≤x) (xh : x≤(37/100)) (pl : (1243/10000)≤p) (ph : p≤(13/100)) : 0 < A0 x p (cap true p) := by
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
end Box0
end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.Box0.identity
#print axioms SparseHalfSuite.DensityWindow.Box0.positive
