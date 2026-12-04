import Main_ForestSharedEnclosures
import Main_ForestMixedDegreePanel
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

def shareQuadratic (m : Method (n:=n)) (s : Fin 4→Expr n) (box : Fin n→QInterval) (l u U : ℚ):Bool:=
  let b:=materialize box
  match m with
  | .ordinary=>checkParametricQuadratic s b l u U
  | .cached=>match (intervalModel b).four s with
    | none=>false
    | some a=>checkQuadratic a l u U
  | .centered axes=>decide (l≤u) && match (jetModel b axes).four (quadraticCoefficientInput s) with
    | none=>false
    | some a=>checkQuadraticJetData a b axes l u U

def shareCubic (m : Method (n:=n)) (s : Fin 4→Expr n) (box : Fin n→QInterval) (l u U : ℚ):Bool:=
  let b:=materialize box
  match m with
  | .ordinary=>checkParametricCubic s b l u U
  | .cached=>match (intervalModel b).four s with
    | none=>false
    | some a=>checkCubic a l u U
  | .centered axes=>decide (l≤u) && match (jetModel b axes).four s with
    | none=>false
    | some a=>checkCubicJetData a b axes l u U

theorem share_quadratic_eq (m : Method (n:=n)) : shareQuadratic m=m.quad:=by
  funext s b l u U;cases m <;>
    simp [shareQuadratic,Method.quad,cachedBernstein,checkJetParametricQuadratic,shared_enclosures_eq,shared_jets_eq]
  case cached=>cases fourEnclosures s b <;> rfl
  case centered axes=>cases coefficientForwardJets (quadraticCoefficientInput s) b axes <;> rfl

theorem share_cubic_eq (m : Method (n:=n)) : shareCubic m=m.cube:=by
  funext s b l u U;cases m <;>
    simp [shareCubic,Method.cube,cachedBernstein,checkJetParametricCubic,shared_enclosures_eq,shared_jets_eq]
  case cached=>cases fourEnclosures s b <;> rfl
  case centered axes=>cases coefficientForwardJets s b axes <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.share_quadratic_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.share_cubic_eq
