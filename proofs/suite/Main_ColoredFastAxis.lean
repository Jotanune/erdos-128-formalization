import Main_ColoredCachedBase
import Main_ColoredAxisDefinitions
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

@[noinline] def safePlainFit (ba:BaseAtlas) (ga:GeoAtlas) (oa:OrdinaryAtlas) (a:Axis):Bool:=
  match a.primitive with
  | .one=>a.offset==0 && a.width==1 && matchDivisor oa.factors a 720
  | .simple f=>a.width==1 && decide ((a.offset,f)∈oa.rows) && matchDivisor oa.factors a 36000000000
  | .base j=>ba.starts[j.val]?==some a.offset && matchDivisor ba.factors a 57600000 &&
       ((ba.rows[(shapeIndex j).val]?).map (fun row=>row.all (fun d=>d<(a.width:Int)))).getD false
  | .geo i j=>ga.starts[9*i.val+j.val]?==some a.offset && a.width==6 && a.divisor==2880 &&
      matchDivisor ga.factors a 2880
  | _=>false

theorem fast_axis_sound (a:Axis):safePlainFit baseAtlas geoAtlas ordinaryAtlas a=plainAxisFits a:=by
  cases h:a.primitive <;> simp only [safePlainFit,plainAxisFits,h,shape_index]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fast_axis_sound
