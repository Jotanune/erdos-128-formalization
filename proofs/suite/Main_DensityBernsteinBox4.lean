import Main_DensityBernstein
namespace SparseHalfSuite.DensityWindow
noncomputable section
namespace Box4
def r0 (v : ℝ) : ℝ := (26553/156250000)*(1-v)^2 + (51481041/310750000000)*v*(1-v) + (100045497/96565562500000)*v^2
def r1 (v : ℝ) : ℝ := (784403/1250000000)*(1-v)^2 + (225236423/310750000000)*v*(1-v) + (430508047/3862622500000)*v^2
def r2 (v : ℝ) : ℝ := (578207/625000000)*(1-v)^2 + (37591649/28250000000)*v*(1-v) + (1614366107/3862622500000)*v^2
def r3 (v : ℝ) : ℝ := (4911/10000000)*(1-v)^2 + (10175613/12430000000)*v*(1-v) + (255766473/772524500000)*v^2
def excess (u v : ℝ) : ℝ := r0 v*(1-u)^3 + r1 v*u*(1-u)^2 + r2 v*u^2*(1-u) + r3 v*u^3
theorem identity (u v : ℝ) : A0 ((21/50)+((2/25))*u) ((1243/10000)+((57/10000))*v) (cap true ((1243/10000)+((57/10000))*v)) = (3/500000)+excess u v := by
  unfold A0 H B T S cap excess r0 r1 r2 r3
  simp only [if_true, Bool.false_eq_true, if_false]
  ring
theorem positive {x p : ℝ} (xl : (21/50)≤x) (xh : x≤(1/2)) (pl : (1243/10000)≤p) (ph : p≤(13/100)) : 0 < A0 x p (cap true p) := by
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
end Box4
end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.Box4.identity
#print axioms SparseHalfSuite.DensityWindow.Box4.positive
