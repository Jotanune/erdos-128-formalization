import Main_ForestCellAmounts
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Scalar data for one residual interval in the terminal degree-cut test.
All endpoints refer to an enclosing box, not to an extremal graph. -/
structure DegreeCell where
  rlo : ℝ
  rhi : ℝ
  dmax : ℝ
  mlo : ℝ
  mhi : ℝ
  J : ℝ
  Aupper : ℝ
  degreeCost : ℝ
  xloylo : ℝ
  xhiyhi : ℝ
  yhi : ℝ
  xhi : ℝ
  cross : ℝ
  imbalance : ℝ
  bias : ℝ
  price : ℝ

def DegreeCell.purity (b : DegreeCell) :=
  2*(b.rlo-2*b.mhi-4*b.J)^2/(b.rhi*(1-2*b.mlo/b.dmax))
def DegreeCell.bx (b : DegreeCell) :=
  max 0 (b.degreeCost*b.J+min 0 (2*b.Aupper-b.degreeCost)*b.mlo)
def DegreeCell.saving (b : DegreeCell) := b.purity-b.imbalance*b.bias
def DegreeCell.cost (b : DegreeCell) :=
  b.bx/b.rlo+b.yhi^2*b.J+b.cross/2-
    (b.xloylo*max 0 b.saving+b.xhiyhi*min 0 b.saving)/4
def DegreeCell.skew (b : DegreeCell) (T : ℝ) :=
  min (min 1 (b.yhi*b.imbalance+b.xhi*b.bias)) (b.price/(4*T))

theorem degree_cell_cost (b : DegreeCell) {r m a D x y L M H : ℝ}
    (j0 : 0≤b.J) (sep : 6*b.J<b.rlo) (room : 2*b.J<b.dmax)
    (r₁ : b.rlo≤r) (r₂ : r≤b.rhi) (m₀ : 0≤b.mlo) (m₁ : b.mlo≤m) (m₂ : m≤b.mhi) (m₃ : b.mhi≤b.J)
    (degree : 2*a≤x*D) (diam : x*D≤b.degreeCost) (ax : a≤b.Aupper)
    (xp : 0≤x) (yp : 0≤y) (yh : y≤b.yhi) (xy₁ : b.xloylo≤x*y) (xy₂ : x*y≤b.xhiyhi)
    (density : x*y*L≤b.cross) (m0 : 0≤M) (h0 : 0≤H) (mu : M≤b.imbalance) (hu : H≤b.bias) :
    let F := 2*(r-2*m-4*b.J)^2/(r*(1-2*m/b.dmax))
    (2*a*m+x*D*(b.J-m))/r+y^2*b.J+x*y*(L/2-(F-M*H)/4)≤b.cost := by
  intro F
  have lp : 0<b.rlo := by linarith only [sep,j0]
  have pure := purity_cell_lower j0 sep room r₁ r₂ m₁ m₂ m₃
  change b.purity≤F at pure
  have ins := interior_cell_upper m₀ m₁ (m₂.trans m₃) ax degree diam
  have raw : 2*a*m+x*D*(b.J-m)≤b.bx := ins.trans (le_max_right _ _)
  have xx := div_le_div₀ (show 0≤b.bx from le_max_left _ _) raw lp r₁
  have yy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ yp yh 2) j0
  have bias := mul_le_mul mu hu h0 (m0.trans mu)
  have save : b.saving≤F-M*H := sub_le_sub pure bias
  have paid := signed_cell_discount (mul_nonneg xp yp) xy₁ xy₂ save
  dsimp only [DegreeCell.cost]
  linarith only [xx,yy,paid,density]

theorem degree_cell_excludes (b : DegreeCell) {T lower C z p : ℝ}
    (pos : 0<T) (p0 : 0≤b.price) (pch : p≤b.price) (zu : z≤min 1 (b.yhi*b.imbalance+b.xhi*b.bias))
    (z0 : 0≤z) (upper : C≤b.cost) (first : lower≤C) (second : 2*T≤C+p*z-2*T*z^2)
    (terminal : b.cost<lower ∨ b.cost+b.price*b.skew T-2*T*(b.skew T)^2<2*T) : False := by
  rcases terminal with cut|half
  · exact (not_lt_of_ge (first.trans upper)) cut
  · have best := capped_charge_vertex pos p0 pch z0 zu
    change p*z-2*T*z^2≤b.price*b.skew T-2*T*(b.skew T)^2 at best
    linarith only [best,upper,second,half]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.degree_cell_cost
#print axioms SparseHalfSuite.Cuts.degree_cell_excludes
