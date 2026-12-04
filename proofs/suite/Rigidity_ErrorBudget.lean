import Rigidity_Deletion
namespace SparseHalfSuite.Deletion
noncomputable section

/-- Uniform loss budget for all deletion masses and core fiber minima in the stated window. -/
theorem error_budget {h l s H M η t : ℝ} (l0 : 0≤l) (lh : l≤h) (small : h≤1/150)
    (smin : 29/150≤s) (H0 : 0≤H) (traceBound : 5*t^2≤H)
    (missing : H+s*l/2≤M)
    (extra : η≤2*(h-l)*H/s+3*l*t+h*l-3*l^2/4) : η≤13/70*M := by
  let k : ℝ := 13/70
  let A : ℝ := k-2*(1/150-l)/(29/150)
  let B : ℝ := k*(29/150)/2-1/150
  have sp : 0<s := by linarith
  have la : l≤1/150 := lh.trans small
  have A0 : 0<A := by dsimp [A,k];linarith
  have lower : (k-A)*s≥2*(h-l) := by
    have := mul_le_mul_of_nonneg_right smin (show 0≤(1/150-l)*(300/29) by exact mul_nonneg (sub_nonneg.mpr la) (by norm_num))
    dsimp [A,k];nlinarith only [this,small]
  have pay : 2*(h-l)*H/s≤(k-A)*H := by
    apply (div_le_iff₀ sp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right lower H0]
  have slack : 0≤20*A*(B+3*l/4)-9*l := by
    have d := mul_nonneg (sub_nonneg.mpr la) (show 0≤1/150-l by linarith)
    dsimp [A,B,k];nlinarith only [d,la]
  have discr := mul_nonneg l0 slack
  have sq := sq_nonneg (10*A*t-3*l)
  have right : 5*A*t^2-3*l*t+l*(B+3*l/4)≥0 := by
    apply nonneg_of_mul_nonneg_right (a:=20*A) _ (by positivity)
    nlinarith only [discr,sq]
  have charged := mul_le_mul_of_nonneg_left traceBound A0.le
  have r := mul_le_mul_of_nonneg_right smin l0
  have u := mul_le_mul_of_nonneg_right small l0
  dsimp only [B,k] at *
  nlinarith only [extra,pay,right,charged,r,u,missing]

theorem rotation_fractions {h m c : ℝ} (small : h≤1/150)
    (massLo : 1/5-h≤m) (massHi : m≤1/5+2*h)
    (pairLo : 2/5-2*h≤c) (pairHi : c≤2/5+h) :
    7/16≤(1/2-c)/m ∧ (1/2-c)/m≤17/29 := by
  have pos : 0<m := by linarith
  constructor
  · apply (le_div_iff₀ pos).mpr;linarith
  · apply (div_le_iff₀ pos).mpr;linarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.error_budget
#print axioms SparseHalfSuite.Deletion.rotation_fractions
