import Main_ColoredBaseKindsData
import Main_ColoredOrdinaryData
import Main_ColoredHistogramLaw
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def primaryLabel (a:ColourSix):Column:=baseAtlas.labelled a++geoAtlas.labelled a++ordinaryAtlas.labelled a
def primaryRaw (c:Column):Column:=baseAtlas.normalized c++geoAtlas.normalized c++ordinaryAtlas.normalized c

def primitiveOrbit (a:ColourSix):Column:=(List.range 720).flatMap (fun p=>primaryLabel (pullLabels a (archive.mapF p)))

def primaryCheck (col:Column) (a:ColourSix):Bool:=
  histogram 23715 (primaryRaw col)==histogram 23715 (primitiveOrbit a)

def primaryBlock (low count:Nat):Bool:=
  match plainColumns with
  | none=>false
  | some cols=>bounded count (fun j=>
    let k:=low+j
    if h:k<1031 then
      match cols[k]? with
      | none=>false
      | some col=>primaryCheck col (archive.plain ⟨k,h⟩)
    else false)

theorem primary_sound (col:Column) (a:ColourSix) {j:Nat} (bound:j<23715) (ok:primaryCheck col a=true):
    (incidence j (primaryRaw col):ℝ)/720=featureMean (fun z=>(incidence j (primaryLabel z):ℝ)) a:=by
  have eq:=congrArg (fun (v:Weights)=>atW v j) (beq_iff_eq.mp ok)
  have pay:incidence j (primaryRaw col)=incidence j (primitiveOrbit a):=by
    simpa only [histogram_at _ _ bound] using eq
  rw [pay]
  exact labelled_histogram j a primaryLabel

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.primary_sound
