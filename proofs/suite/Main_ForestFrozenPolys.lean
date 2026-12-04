import Main_ForestPricedBernstein
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

abbrev FrozenFour (n : ℕ) := Option (Vector (JetData n) 4)

def frozenQuad {b : Fin n→QInterval} {axes : List (Fin n)} (f : PackedQuadratic (jetModel b axes)) :
    FrozenFour n := (PricedNode.four f.coeffs).map Vector.ofFn

def frozenCube {b : Fin n→QInterval} {axes : List (Fin n)} (f : Fin 4→ PricedNode (jetModel b axes)) :
    FrozenFour n := (PricedNode.four f).map Vector.ofFn

def FrozenCheck (c : FrozenFour n) (b : Fin n→QInterval) (axes : List (Fin n))
    (cube : Bool) (lo hi u : ℚ) : Bool :=
  match c with
  | none => false
  | some v => decide (lo≤hi) && if cube then checkCubicJetData (fun i=>v[i]) b axes lo hi u
                                 else checkQuadraticJetData (fun i=>v[i]) b axes lo hi u

theorem frozen_quad_agrees (b : Fin n→QInterval) (axes : List (Fin n))
    (f : PackedQuadratic (jetModel b axes)) (l h u : ℚ) :
    FrozenCheck (frozenQuad f) b axes false l h u = (smoothEngine b axes).quad f l h u := by
  unfold frozenQuad smoothEngine
  cases a : PricedNode.four f.coeffs <;> simp [FrozenCheck,a]

theorem frozen_cube_agrees (b : Fin n→QInterval) (axes : List (Fin n))
    (f : Fin 4→PricedNode (jetModel b axes)) (l h u : ℚ) :
    FrozenCheck (frozenCube f) b axes true l h u = (smoothEngine b axes).cube f l h u := by
  unfold frozenCube smoothEngine
  cases a : PricedNode.four f <;> simp [FrozenCheck,a]

/-- Every stored coefficient has been evaluated before iteration over degree intervals. -/
structure FrozenSide (n : ℕ) where
  positive : FrozenFour n
  negative : FrozenFour n
  bare : FrozenFour n
  one : FrozenFour n
  capacity : FrozenFour n
  half : FrozenFour n
  flip : FrozenFour n
  tail : FrozenFour n

def freezeSide {b : Fin n→QInterval} {axes : List (Fin n)} (x : PackedInput (jetModel b axes))
    (w : Multipliers) (o : ForestObservable) (high : Bool) : FrozenSide n :=
  let f := packedIntercept w o high x
  let s := packedSlope w o high x
  let endCost (a : Choice) := frozenQuad (packedAffine f s (a.packedEndpoint x))
  ⟨frozenQuad (packedSign s true),frozenQuad (packedSign s false),frozenQuad f,
   endCost .one,endCost .capacity,endCost .lowerHalf,endCost .flip,
   frozenCube (packedHigher f (packedTail x) s x.h)⟩

def FrozenSide.endpoint (s : FrozenSide n) (a : Choice) :=
  match a with
  | .one=>s.one | .capacity=>s.capacity | .lowerHalf | .upperHalf=>s.half | .flip=>s.flip | .tail=>s.tail

def FrozenSide.accept (s : FrozenSide n) (b : Fin n→QInterval) (axes : List (Fin n))
    (high : Bool) (rule : SlabRule) (l u lo hi : ℚ) : Bool :=
  let q f := FrozenCheck f b axes false lo hi
  match rule with
  | .vacant=>decide (u<l)
  | .endpoint a=>
    (a.guard high lo && q (if a.positive then s.positive else s.negative) 0) &&
    FrozenCheck (s.endpoint a) b axes (match a with | .tail=>true | _=>false) lo hi 0
  | .mixed A B F=>((q s.bare F && q s.positive (-A)) && q s.negative B) &&
      decide (F+max (max (A*l) (A*u)) (max (B*l) (B*u))≤0)

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_quad_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_cube_agrees
