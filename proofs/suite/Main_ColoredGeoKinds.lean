import Main_ColoredBaseKinds
import Main_ColoredGeoEncoding
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def kind : Fin 9→PairKind:=![.one,.mass,.xx,.yy,.xy,.internal,.large,.crossing,.total]
def coordinates : List (Fin 9×Fin 9):=(List.finRange 9).flatMap (fun i=>
  ((List.finRange 9).filter (i≤·)).map (fun j=>(i,j)))

structure GeoAtlas where
  starts:Array Nat
  factors:Weights

def GeoAtlas.labelled (g:GeoAtlas) (a:ColourSix):Column:=
  let tag:=pairTag (a.1 4) (a.1 5) (a.2 4 5)
  let l:Fin 9→Nat:=fun i=>pairNumerator (kind i) (a.1 0) (a.1 1) (a.2 0 1)
  let r:Fin 9→Nat:=fun i=>pairNumerator (kind i) (a.1 2) (a.1 3) (a.2 2 3)
  coordinates.filterMap (fun (i,j)=>do
    let start←g.starts[9*i.val+j.val]?
    let v:=l i*r j
    if v=0 then none else some (start+tag,(v:Int)))

def GeoAtlas.normalized (g:GeoAtlas) (c:Column):Column:=
  c.filter (fun e=>atW g.factors e.1=1)

theorem label_moment {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (i j:Fin 9) (t:Nat) (u:Fin 6→I):
    let a:=observation E S u
    ((if pairTag (a.1 4) (a.1 5) (a.2 4 5)=t then
      pairNumerator (kind i) (a.1 0) (a.1 1) (a.2 0 1)*pairNumerator (kind j) (a.1 2) (a.1 3) (a.2 2 3) else 0:Nat):ℝ)/4=
      geoSample (Minimum.matrixOf E) S (kind i) (u 0,u 1)*geoSample (Minimum.matrixOf E) S (kind j) (u 2,u 3)*
      pairClass E S t (u 4,u 5):=
  product_numerator_exact E S (kind i) (kind j) t u

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.label_moment
