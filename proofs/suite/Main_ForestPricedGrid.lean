import Main_ForestPricedBernstein
import Main_ForestSharedRows
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions
variable {n : ℕ} {α : Type}

def ordinaryHinge {d : TapeModel 15 α} (p : Piece):PricedNode d×PricedNode d:=
  match p with
  | .low=>(.var 3,.const (-1))
  | .high=>(.const 0,.const 0)
  | .crossing=>(.var 10,.const 0)

def smoothHinge {d : TapeModel 6 α} (p : Piece) (q : PricedNode d):PricedNode d×PricedNode d:=
  match p with
  | .low=>(q,.const (-1))
  | .high=>(.const 0,.const 0)
  | .crossing=>(.var 5,.const 0)

def pricedRule {m : Method (n:=n)} {box : Fin n→QInterval} (e : PriceEngine m box α)
    (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput e.model)
    (rule : SlabRule) (l u lo hi : ℚ):Bool:=
  match rule with
  | .vacant=>decide (u<l)
  | .endpoint a=>pricedChoice e w o high x a lo hi
  | .mixed A B F=>pricedMix e (packedIntercept w o high x) (packedSlope w o high x) lo hi l u A B F

def plainSlab (g : Slab) (b : Fin 15→QInterval) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ):Bool:=
  let box:=materialize (slabBox b lo g.endAt)
  let e:=plainEngine box
  let z:=ordinaryHinge (d:=e.model) g.piece
  let x:=(packedCut (d:=e.model) fixed).input w o J H z.1 z.2
  let side high rule:=pricedRule e w o high x rule (leftPrice high lo (b 4).hi)
    (rightPrice high lo (b 4).lo (alphaHi b)) lo g.endAt
  ((decide (lo≤g.endAt) && g.piece.eligible (b 3) lo g.endAt) && side false g.lowRule) && side true g.highRule

theorem plain_slab_eq (g : Slab) (b : Fin 15→QInterval) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ):plainSlab g b w o J H fixed lo=g.check .cached w o J H fixed b lo:=by
  have side (high : Bool) (p : Piece) (rule : SlabRule):
      let e:=plainEngine (materialize (slabBox b lo g.endAt))
      let z:=ordinaryHinge (d:=e.model) p
      let x:=(packedCut (d:=e.model) fixed).input w o J H z.1 z.2
      pricedRule e w o high x rule (leftPrice high lo (b 4).hi) (rightPrice high lo (b 4).lo (alphaHi b)) lo g.endAt=
        rule.accept .cached w o J H fixed high p b lo g.endAt:=by
    cases rule <;> cases p <;> simp only [pricedRule,SlabRule.accept,priced_choice_eq,priced_mix_eq,
      project_packedSlope,project_packedIntercept,project_PackedObservations_input,project_packedCut,
      ordinaryHinge,Piece.hinge,materialize_eq] <;> rfl
  exact congrArg₂ (· && ·) (congrArg (_ && ·) (side false g.piece g.lowRule)) (side true g.piece g.highRule)

def smoothSlab (g : Slab) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ):Bool:=
  let box:=materialize (rawBounds b lo g.endAt)
  let e:=smoothEngine box [0,1,2]
  let obs:=packedRaw (d:=e.model) (currentCap b fixed)
  let z:=smoothHinge g.piece obs.q
  let x:=obs.input w o J H z.1 z.2
  let fields:=materialize (baseBox b)
  let side high rule:=pricedRule e w o high x rule (leftPrice high lo (fields 4).hi)
    (rightPrice high lo (fields 4).lo (alphaHi fields)) lo g.endAt
  ((decide (lo≤g.endAt) && g.piece.eligible (fields 3) lo g.endAt) && side false g.lowRule) && side true g.highRule

theorem smooth_slab_eq (g : Slab) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ):smoothSlab g b w o J H fixed lo=rawSlabCheck g (.centered [0,1,2]) b w o J H fixed lo:=by
  let fields:=materialize (baseBox b)
  have side (high : Bool) (p : Piece) (rule : SlabRule):
      let e:=smoothEngine (materialize (rawBounds b lo g.endAt)) [0,1,2]
      let obs:=packedRaw (d:=e.model) (currentCap b fixed)
      let z:=smoothHinge p obs.q
      let x:=obs.input w o J H z.1 z.2
      pricedRule e w o high x rule (leftPrice high lo (fields 4).hi) (rightPrice high lo (fields 4).lo (alphaHi fields)) lo g.endAt=
        rawRule rule (.centered [0,1,2]) w o J H b fixed high p lo g.endAt:=by
    have qid {d : TapeModel 6 (JetData 6)} (c : Option ℚ) : (packedRaw (d:=d) c).q.code=(rawObs c).q:=
      congrArg Observations.q (project_packedRaw (d:=d) c)
    cases rule <;> cases p <;> simp only [pricedRule,rawRule,priced_choice_eq,priced_mix_eq,
      project_packedSlope,project_packedIntercept,project_PackedObservations_input,project_packedRaw,
      smoothHinge,rawHinge,qid,fields,materialize_eq] <;> rfl
  unfold smoothSlab rawSlabCheck
  dsimp only
  rw [side false g.piece g.lowRule,side true g.piece g.highRule,materialize_eq]

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.plain_slab_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.smooth_slab_eq
