import Main_ForestPricedExpressions
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ} {α : Type}

structure PriceEngine (m : Method (n:=n)) (box : Fin n→QInterval) (α : Type) where
  model : TapeModel n α
  quad : PackedQuadratic model→ℚ→ℚ→ℚ→Bool
  cube : (Fin 4→PricedNode model)→ℚ→ℚ→ℚ→Bool
  quad_project : ∀ f,quad f=m.quad f.code.coeffs box
  cube_project : ∀ c,cube c=m.cube (fun k=>(c k).code) box

def plainEngine (box : Fin n→QInterval):PriceEngine .cached box QInterval where
  model:=intervalModel box
  quad:=fun f=>match PricedNode.four f.coeffs with
    | none=>fun _ _ _=>false
    | some a=>checkQuadratic a
  cube:=fun c=>match PricedNode.four c with
    | none=>fun _ _ _=>false
    | some a=>checkCubic a
  quad_project:=by
    intro f;funext lo hi U
    rw [PricedNode.four_eq,project_PackedQuadratic_coeffs,shared_enclosures_eq]
    cases h:fourEnclosures f.code.coeffs box <;> simp [Method.quad,cachedBernstein,h]
  cube_project:=by
    intro c;funext lo hi U
    rw [PricedNode.four_eq,shared_enclosures_eq]
    cases h:fourEnclosures (fun k=>(c k).code) box <;> simp [Method.cube,cachedBernstein,h]

def smoothEngine (box : Fin n→QInterval) (axes : List (Fin n)):PriceEngine (.centered axes) box (JetData n) where
  model:=jetModel box axes
  quad:=fun f=>match PricedNode.four f.coeffs with
    | none=>fun _ _ _=>false
    | some a=>fun l u U=>decide (l≤u) && checkQuadraticJetData a box axes l u U
  cube:=fun c=>match PricedNode.four c with
    | none=>fun _ _ _=>false
    | some a=>fun l u U=>decide (l≤u) && checkCubicJetData a box axes l u U
  quad_project:=by
    intro f;funext lo hi U
    rw [PricedNode.four_eq,project_PackedQuadratic_coeffs,shared_jets_eq]
    have same : quadraticCoefficientInput f.code.coeffs=f.code.coeffs:=by funext k;fin_cases k <;> rfl
    cases h:coefficientForwardJets f.code.coeffs box axes <;> simp [Method.quad,checkJetParametricQuadratic,same,h]
  cube_project:=by
    intro c;funext lo hi U
    rw [PricedNode.four_eq,shared_jets_eq]
    cases h:coefficientForwardJets (fun k=>(c k).code) box axes <;> simp [Method.cube,checkJetParametricCubic,h]

def pricedChoice {m : Method (n:=n)} {box : Fin n→QInterval} (e : PriceEngine m box α)
    (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput e.model)
    (a : Choice) : ℚ→ℚ→Bool:=
  let f:=packedIntercept w o high x
  let s:=packedSlope w o high x
  let sign:=e.quad (packedSign s a.positive)
  let fee:=match a with
    | .tail=>e.cube (packedHigher f (packedTail x) s x.h)
    | _=>e.quad (packedAffine f s (a.packedEndpoint x))
  fun l u=>(a.guard high l && sign l u 0) && fee l u 0

def pricedMix {m : Method (n:=n)} {box : Fin n→QInterval} (e : PriceEngine m box α)
    (f : PackedQuadratic e.model) (s : PackedLinear e.model):ℚ→ℚ→ℚ→ℚ→ℚ→ℚ→ℚ→Bool:=
  let fee:=e.quad f
  let neg:=e.quad (packedSign s true)
  let pos:=e.quad (packedSign s false)
  fun lo hi l u A B F=>((fee lo hi F && neg lo hi (-A)) && pos lo hi B) &&
    decide (F+max (max (A*l) (A*u)) (max (B*l) (B*u))≤0)

theorem priced_choice_eq {m : Method (n:=n)} {box : Fin n→QInterval} (e : PriceEngine m box α)
    (w : Multipliers) (o : ForestObservable) (high : Bool) (x : PackedInput e.model) (a : Choice):
    pricedChoice e w o high x a=choiceCheck a m w o high x.code box:=by
  cases a <;> simp only [pricedChoice,choiceCheck,e.quad_project,e.cube_project,project_packedSign,
    project_packedHigher,project_packedTail,project_packedAffine,project_Choice_packedEndpoint,project_packedIntercept,project_packedSlope] <;> rfl

theorem priced_mix_eq {m : Method (n:=n)} {box : Fin n→QInterval} (e : PriceEngine m box α)
    (f : PackedQuadratic e.model) (s : PackedLinear e.model):
    pricedMix e f s=mixedCheck m f.code s.code box:=by
  simp only [pricedMix,mixedCheck,e.quad_project,project_packedSign]
  rfl

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.priced_choice_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.priced_mix_eq
