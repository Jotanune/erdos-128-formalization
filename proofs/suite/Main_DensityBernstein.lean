import Main_DensityMatching
namespace SparseHalfSuite.DensityWindow
noncomputable section

def T : ℝ := 23/1000
def cap (diluted : Bool) (p : ℝ) : ℝ := if diluted then 400*p/1243 else 1/25
def S (x p i : ℝ) := x/2-(p-i)
def N (x p i : ℝ) := x*(1-x)-(p-i)
def H (x p i : ℝ) := (1-x+(1/2-x))*S x p i+x*(1/2-x)^2
def B (x p i : ℝ) := i/2+(1/2-x)*p
def A0 (x p i : ℝ) := 2*T*H x p i-B x p i*S x p i
def U (x p i : ℝ) := x*(2*(x*(1/2-x)-(p-i))*(B x p i*S x p i-T*H x p i)+(p-i)*T*S x p i)-
  (N x p i)^2*(1/2-x)*S x p i/30
def A1 (x p i : ℝ) := 264*x^3*(1/2-x)*S x p i*A0 x p i+(48*x*(1/2-x)*S x p i-(N x p i)^2)*U x p i

theorem affine_coordinate {lo hi x : ℝ} (width : lo<hi) (l : lo≤x) (r : x≤hi) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ x=lo+(hi-lo)*t := by
  refine ⟨(x-lo)/(hi-lo),div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr width.le),?_,?_⟩
  · exact (div_le_one (sub_pos.mpr width)).mpr (by linarith)
  · field_simp [ne_of_gt (sub_pos.mpr width)]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.affine_coordinate
