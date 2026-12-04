import Main_ForestCellReplay
import Main_ForestBlockSkew
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Scalar quantities passed from an actual marked cut to a rational
terminal. The last two coordinates are upper bounds for its residual
energy and degree-weighted bias. -/
structure CutAmounts where
  x : ℝ
  y : ℝ
  r : ℝ
  t : ℝ
  i : ℝ
  a : ℝ
  L : ℝ
  P : ℝ
  D : ℝ
  Dx : ℝ
  J : ℝ
  H : ℝ
  α : ℝ

def CutAmounts.q (z : CutAmounts) := 1-1/(2*z.y)
def CutAmounts.s (z : CutAmounts) := (z.r/2-z.t/z.y^2)/z.q
def CutAmounts.rest (z : CutAmounts) := max (1-z.α/z.y) ((z.r/2)/z.s)
def CutAmounts.top (z : CutAmounts) (m : ℝ) :=
  (z.s-z.r-2*(1-z.q/z.rest)*m)/z.s

structure Encloses (b : DegreeCell) (z : CutAmounts) (m M : ℝ) : Prop where
  sameJ : b.J=z.J
  sameD : b.dmax=z.D
  pure : 6*b.J<b.rlo
  room : 2*b.J<b.dmax
  rlo : b.rlo≤z.r
  rhi : z.r≤b.rhi
  nonnegative : 0≤b.mlo
  left : b.mlo≤m
  right : m≤b.mhi
  residual : b.mhi≤b.J
  interior : z.a≤b.Aupper
  ceiling : z.x*z.Dx≤b.degreeCost
  xhi : z.x≤b.xhi
  yhi : z.y≤b.yhi
  crosslo : b.xloylo≤z.x*z.y
  crosshi : z.x*z.y≤b.xhiyhi
  density : z.x*z.y*z.L≤b.cross
  imbalance : M≤b.imbalance
  bias : z.H≤b.bias
  price : max 0 (z.P-4*z.t)≤b.price

/-- What the interval replay checks. This predicate contains only real
scalars; it refers to neither a graph nor its optimum. Intervals discarded
by the signed-mean guard need not be included. -/
def DegreeGrid (z : CutAmounts) : Prop :=
  ∀ m M,0≤m → m≤z.J → 0≤M → M≤1 →
    M≤1-2*z.L+2*max 0 ((z.s-z.r)/z.s) →
    (z.q<z.rest → 2*z.L-1≤z.top m ∧ M≤1-2*z.L+2*max 0 (z.top m)) →
    ∃ b : DegreeCell,Encloses b z m M ∧
      (b.cost<z.i ∨ b.cost+b.price*b.skew z.t-2*z.t*(b.skew z.t)^2<2*z.t)

theorem scalar_grid_excludes (z : CutAmounts) (grid : DegreeGrid z) {m M H : ℝ}
    (xp : 0≤z.x) (yp : 0≤z.y) (total : z.x+z.y=1) (t0 : 0<z.t)
    (degree : 2*z.a≤z.x*z.Dx) (m0 : 0≤m) (mj : m≤z.J) (M0 : 0≤M) (M1 : M≤1)
    (H0 : 0≤H) (H1 : H≤1) (Hcap : H≤z.H)
    (plain : M≤1-2*z.L+2*max 0 ((z.s-z.r)/z.s))
    (correction : z.q<z.rest → 2*z.L-1≤z.top m ∧ M≤1-2*z.L+2*max 0 (z.top m)) :
    let F := 2*(z.r-2*m-4*z.J)^2/(z.r*(1-2*m/z.D))
    let price := max 0 (z.P-4*z.t)
    let zz := min (z.y*M+z.x*H) (price/(4*z.t))
    let cost := (2*z.a*m+z.x*z.Dx*(z.J-m))/z.r+z.y^2*z.J+z.x*z.y*(z.L/2-(F-M*H)/4)
    z.i≤cost → 2*z.t≤cost+price*zz-2*z.t*zz^2 → False := by
  intro F price atValue cost first second
  obtain ⟨b,fit,terminal⟩:=grid m M m0 mj M0 M1 plain correction
  have cap := degree_cell_cost b (r:=z.r) (m:=m) (a:=z.a) (D:=z.Dx) (x:=z.x) (y:=z.y) (L:=z.L) (M:=M) (H:=H)
    (fit.sameJ ▸ m0.trans mj) fit.pure fit.room fit.rlo fit.rhi fit.nonnegative fit.left fit.right fit.residual
    degree fit.ceiling fit.interior xp yp fit.yhi fit.crosslo fit.crosshi fit.density M0 H0 fit.imbalance (Hcap.trans fit.bias)
  rw [fit.sameJ,fit.sameD] at cap
  change cost≤b.cost at cap
  have nn : 0≤price := le_max_left _ _
  have small : atValue≤z.y*M+z.x*H := min_le_left _ _
  have one : z.y*M+z.x*H≤1 := by linarith only [mul_le_mul_of_nonneg_left M1 yp,mul_le_mul_of_nonneg_left H1 xp,total]
  have up : z.y*M+z.x*H≤b.yhi*b.imbalance+b.xhi*b.bias := add_le_add
    (mul_le_mul fit.yhi fit.imbalance M0 (yp.trans fit.yhi)) (mul_le_mul fit.xhi (Hcap.trans fit.bias) H0 (xp.trans fit.xhi))
  have an : 0≤atValue := le_min (add_nonneg (mul_nonneg yp M0) (mul_nonneg xp H0)) (div_nonneg nn (by positivity))
  exact degree_cell_excludes b t0 (nn.trans fit.price) fit.price (le_min (small.trans one) (small.trans up)) an cap first second terminal
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.scalar_grid_excludes
