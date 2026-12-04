import Main_ColoredFamilyData
import Main_ColoredBaseKindsData
import Main_ColoredOrdinaryData
import Main_ColoredMarkedOrbitData
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def disjointAxes (xs:List Axis):Prop:=
  (xs.map Axis.primitive).Nodup ∧ xs.Pairwise (fun a b=>a.offset+a.width≤b.offset) ∧ ∀ a∈xs,0<a.width ∧ 0<a.divisor
instance (xs:List Axis):Decidable (disjointAxes xs):=by unfold disjointAxes;infer_instance

def markAxisFits (a:Axis):Bool:=
  a.width==1 && a.offset<markedAtlas.factors.size && atW markedAtlas.factors a.offset*a.divisor==14400000 &&
  match a.primitive with
  | .one=>a.offset==0
  | .markMass=>decide ((a.offset,none)∈markedAtlas.rows)
  | .mark f=>decide ((a.offset,some f)∈markedAtlas.rows)
  | _=>false

def matchDivisor (weights:Weights) (a:Axis) (factor:Int):Bool:=
  a.offset+a.width≤weights.size && bounded a.width (fun j=>atW weights (a.offset+j)*a.divisor==factor)

def plainAxisFits (a:Axis):Bool:=
  match a.primitive with
  | .one=> a.offset==0 && a.width==1 && matchDivisor ordinaryAtlas.factors a 720
  | .simple f=>a.width==1 && decide ((a.offset,f)∈ordinaryAtlas.rows) && matchDivisor ordinaryAtlas.factors a 36000000000
  | .base j=> baseAtlas.starts[j.val]?==some a.offset && matchDivisor baseAtlas.factors a 57600000 &&
       ((baseAtlas.rows[(baseFlags j).val]?).map (fun row=>row.all (fun d=>d<(a.width:Int)))).getD false
  | .geo i j=> geoAtlas.starts[9*i.val+j.val]?==some a.offset && a.width==6 && a.divisor==2880 &&
      matchDivisor geoAtlas.factors a 2880
  | _=>false

theorem match_divisor_at (v:Weights) (a:Axis) (factor:Int) (good:matchDivisor v a factor=true)
    (j:Nat) (fit:j<a.width):atW v (a.offset+j)*a.divisor=factor:=by
  simp only [matchDivisor,Bool.and_eq_true] at good
  exact beq_iff_eq.mp ((bounded_iff _ _).mp good.2 j fit)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.match_divisor_at
