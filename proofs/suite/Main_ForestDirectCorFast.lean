import Main_ForestDirectCorCache
import Main_ForestDirectCorTable
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions

def low (r : Tape→Option QInterval) (b : OuterRecord) (e : Tape) (v : ℚ):Bool:=
  floorCheck e (baseBox b) v || (r e).any (fun c=>decide (v≤c.lo))
def high (r : Tape→Option QInterval) (b : OuterRecord) (e : Tape) (v : ℚ):Bool:=
  e.checkUpper (baseBox b) v || (r e).any (fun c=>decide (c.hi≤v))

def fastPanel (r : Tape→Option QInterval) (b : OuterRecord) (d : PanelParameters) : Bool:=
  decide (0<d.sLo ∧ 6*d.base.J<d.base.rlo ∧ 2*d.base.J<d.base.dmax ∧
    0<d.target ∧ d.target≤bandBottom ∧ d.costLo≤b.cost bandBottom) &&
  low r b sE d.sLo && high r b sE d.sHi && high r b sigmaE d.sigma &&
  low r b qE 0 && high r b qE d.qHi && low r b restE d.restLo &&
  low r b densityE d.densityLo && low r b rE d.base.rlo && high r b rE d.base.rhi &&
  high r b insideE d.base.Aupper && high r b degreeCostE d.base.degreeCost &&
  high r b xE d.base.xhi && high r b yE d.base.yhi &&
  low r b xyE d.base.xloylo && high r b xyE d.base.xhiyhi &&
  high r b (crossE d.costLo) d.base.cross && high r b biasPriceE d.base.price &&
  high r b degreeE d.base.dmax

def fastMoments (r : Tape→Option QInterval) (v : MomentWitness) (b : OuterRecord) : Bool:=
  high r b qE v.qHi && low r b leftE v.lo && low r b directionE v.linear &&
  high r b smoothAllowance v.rhs && high r b slopeE v.coeff && high r b meanE v.intercept &&
  high r b smoothPositive v.positive && low r b hE v.hLo && decide (0<v.hLo)

def fastRange (r : Tape→Option QInterval) (v : MomentWitness) (b : OuterRecord) (d : PanelParameters) : Bool:=
  let k:=4+4*bandBottom
  decide (v.qHi≤v.upper ∨ (0≤2*k*v.upper+v.linear ∧ v.rhs≤k*v.upper^2+v.linear*v.upper)) ||
    (decide (0<d.base.dmax ∧ v.qHi≤d.base.dmax) && high r b (smoothRight d.base.dmax) v.upper)

def run (r : Tape→Option QInterval) (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) (n : ℕ):Bool:=
  decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 3/8≤b.xl ∧ 0<n ∧ v.bills d) &&
  fastPanel r b d && fastMoments r v b && fastRange r v b d && decide (∀ k : Fin n,d.passes n k=true)

def fastAccepts (row : DirectRow):Bool:=
  let b:=row.region
  let data:=prepared b
  run (fast b data) b row.panel row.moment row.pieces

theorem fast_agrees (row : DirectRow): fastAccepts row=accepts row:=by
  dsimp only [fastAccepts]
  rw [funext (cached_bounds row.region)]
  rfl

def fastTable (s : String) (size : ℕ):Bool:=
  match readDirectTable s with
  | none=>false
  | some rows=>decide (rows.length=size) && rows.all fastAccepts

theorem fast_table_sound (s : String) (size : ℕ):fastTable s size=checkTable s size:=by
  unfold fastTable checkTable
  rw [funext fast_agrees]
  cases readDirectTable s <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.fast_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.fast_table_sound
