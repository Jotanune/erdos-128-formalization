import Main_ForestFrozenPolys
import Main_ForestPricedGrid
import Main_ForestWideDegree
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions
variable {n : ℕ}

theorem frozen_rule_eq (b : Fin n→QInterval) (axes : List (Fin n)) (x : PackedInput (jetModel b axes))
    (w : Multipliers) (o : ForestObservable) (high : Bool) (rule : SlabRule) (l u lo hi : ℚ) :
    (freezeSide x w o high).accept b axes high rule l u lo hi =
      pricedRule (smoothEngine b axes) w o high x rule l u lo hi := by
  cases rule with
  | vacant => rfl
  | mixed A B F =>
    simp only [FrozenSide.accept,freezeSide,pricedRule,pricedMix,frozen_quad_agrees]
  | endpoint a =>
    cases a <;> simp only [FrozenSide.accept,FrozenSide.endpoint,freezeSide,pricedRule,pricedChoice,
      Choice.positive,Bool.false_eq_true,if_true,if_false,frozen_quad_agrees,frozen_cube_agrees]; rfl

structure FrozenPiece where
  coordinates : Fin 6 → QInterval
  low : FrozenSide 6
  high : FrozenSide 6

def freezePiece (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (v w₁ : ℚ) : FrozenPiece :=
  let box := materialize (rawBounds b v w₁)
  let obs := packedRaw (d:=jetModel box [0,1,2]) (currentCap b fixed)
  let z := smoothHinge p obs.q
  let x := obs.input w o J H z.1 z.2
  ⟨box,freezeSide x w o false,freezeSide x w o true⟩

def FrozenPiece.testSide (stored : FrozenPiece) (high : Bool) (r : SlabRule) (l u lo hi : ℚ) :=
  (if high then stored.high else stored.low).accept stored.coordinates [0,1,2] high r l u lo hi

theorem frozen_piece_rule (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed high : Bool) (rule : SlabRule) (lo hi v w₁ : ℚ) :
    (freezePiece p b w o J H fixed v w₁).testSide high rule (leftPrice high lo (baseBox b 4).hi)
      (rightPrice high lo (baseBox b 4).lo (alphaHi (baseBox b))) lo hi =
      wideRawRule rule (.centered [0,1,2]) w o J H b fixed high p lo hi v w₁ := by
  have qid {d : TapeModel 6 (JetData 6)} (c : Option ℚ) : (packedRaw (d:=d) c).q.code=(rawObs c).q :=
    congrArg Observations.q (project_packedRaw (d:=d) c)
  cases high <;> simp only [FrozenPiece.testSide,freezePiece,Bool.false_eq_true,if_true,if_false,frozen_rule_eq]
  all_goals cases rule <;> cases p <;> simp only [pricedRule,wideRawRule,priced_choice_eq,priced_mix_eq,
    project_packedSlope,project_packedIntercept,project_PackedObservations_input,project_packedRaw,
    smoothHinge,rawHinge,qid,materialize_eq] <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_rule_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_piece_rule
