import Main_ForestVectorJets
import Main_ForestDirectCorRequested
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def modelQuad {n : ℕ} {m : TapeModel n (JetData n)} (f : PackedQuadratic m) :
    FrozenFour n := (PricedNode.four f.coeffs).map Vector.ofFn

def modelCube {n : ℕ} {m : TapeModel n (JetData n)} (f : Fin 4 → PricedNode m) :
    FrozenFour n := (PricedNode.four f).map Vector.ofFn

def vectorSide {n : ℕ} {m : TapeModel n (JetData n)} (x : PackedInput m)
    (w : Multipliers) (o : ForestObservable) (high : Bool) : DeferredSide n :=
  let f := packedIntercept w o high x
  let s := packedSlope w o high x
  let endCost (a : Choice) := modelQuad (packedAffine f s (a.packedEndpoint x))
  ⟨Thunk.mk (fun _=>modelQuad (packedSign s true)),Thunk.mk (fun _=>modelQuad (packedSign s false)),
   Thunk.mk (fun _=>modelQuad f),Thunk.mk (fun _=>endCost .one),Thunk.mk (fun _=>endCost .capacity),
   Thunk.mk (fun _=>endCost .lowerHalf),Thunk.mk (fun _=>endCost .flip),
   Thunk.mk (fun _=>modelCube (packedHigher f (packedTail x) s x.h))⟩

@[noinline] def pieceFromCoordinates (coords : Vector QInterval 6)
    (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) : DeferredPiece :=
  let box : Fin 6 → QInterval := fun i=>coords[i.val]
  let obs:=packedRaw (d:=vectorJetModel box [0,1,2]) (currentCap b fixed)
  let z:=smoothHinge p obs.q
  let x:=obs.input w o J H z.1 z.2
  ⟨box,vectorSide x w o false,vectorSide x w o true⟩

def vectorPiece (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo hi : ℚ) : DeferredPiece :=
  pieceFromCoordinates (Vector.ofFn (rawBounds b lo hi)) p b w o J H fixed

theorem vector_piece_agrees (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fix : Bool) (a c : ℚ) :
    vectorPiece p b w o J H fix a c=deferPiece p b w o J H fix a c := rfl

def vectorCell (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (storedLow storedHigh : DeferredPiece)
    (lo : ℚ) (g : Slab) : Bool :=
  let box:=baseBox b
  let range:=outerDegreeEnd g.piece lo g.endAt (domainTop box)
  let piece:=match g.piece with
    | .low=>storedLow | .high=>storedHigh
    | .crossing=>vectorPiece .crossing b w o J H fixed lo g.endAt
  let check side r:=piece.testSide side r (leftPrice side lo (box 4).hi)
    (rightPrice side lo (box 4).lo (alphaHi box)) lo g.endAt
  decide (0≤lo ∧ range.1≤lo ∧ lo≤g.endAt ∧ g.endAt≤range.2) &&
    g.piece.eligible (box 3) lo g.endAt && check false g.lowRule && check true g.highRule


def vectorGrid (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab) : Bool :=
  let box:=baseBox b
  let top:=domainTop box
  let low:=vectorPiece .low b w o J H fixed 0 top
  let high:=vectorPiece .high b w o J H fixed 0 top
  decide (3/8≤b.xl ∧ 0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (vectorCell b w o J H fixed low high) top 0 gs


def vectorRow (strong : Bool) (r : JointRecord) : Bool :=
  (if strong then Correlated.energyDomain r else legacyEnergy r) &&
    vectorGrid r.region r.left .residual r.energy.base.J r.energy.base.bias r.fixed r.residual &&
    vectorGrid r.region r.right .absolute r.energy.base.J r.energy.base.bias r.fixed r.absolute

def vectorTable (strong : Bool) (s : String) (n : ℕ) : Bool :=
  match readJoints s with
  | none=>false
  | some rows=>decide (rows.length=n) && rows.all (vectorRow strong)

theorem vector_table_agrees (strong : Bool) : vectorTable strong=frozenTable strong :=
  (show vectorTable strong = deferredTable strong from rfl).trans (deferred_table_agrees strong)

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.vector_piece_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.vector_table_agrees
