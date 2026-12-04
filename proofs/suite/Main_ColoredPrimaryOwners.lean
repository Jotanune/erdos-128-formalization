import Main_ColoredAxisGeometry
import Main_ColoredPrimarySelectors
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def ownerAxis (xs:List Axis) (j:Nat):Option Primitive:=
  (xs.find? (fun a=>a.offset≤j && j<a.offset+a.width)).map Axis.primitive

def plainGeometry:Bool:=
  axes0.all (fun a=>bounded a.width (fun j=>ownerAxis axes0 (a.offset+j)==some a.primitive)) &&
  (List.finRange 28).all (fun i=>axes0.any (fun a=>a.primitive==.base i)) &&
  coordinates.all (fun p=>axes0.any (fun a=>a.primitive==.geo p.1 p.2)) &&
  ordinaryAtlas.rows.all (fun (t,f)=>ownerAxis axes0 t==some (.simple f)) &&
  ownerAxis axes0 0==some .one &&
  axes0.all (fun a=>bounded a.width (fun j=>
    let scale:=match a.primitive with | .one=>1 | .base _=>80000 | .geo _ _=>4 | .simple _=>50000000 | _=>0
    a.offset+j<23715 && primaryFactor (a.offset+j)*a.divisor==720*scale))

theorem plain_geometry : plainGeometry=true := by native_decide

theorem plain_coordinate (a:Axis) (ha:a∈axes0) {j:Nat} (bound:j<a.width):ownerAxis axes0 (a.offset+j)=some a.primitive:=by
  have check:=plain_geometry
  simp only [plainGeometry,Bool.and_eq_true] at check
  exact beq_iff_eq.mp ((bounded_iff _ _).mp (List.all_eq_true.mp check.1.1.1.1.1 a ha) j bound)

theorem base_descriptor (k:Fin 28):∃ a∈axes0,a.primitive=.base k:=by
  have check:=plain_geometry
  simp only [plainGeometry,Bool.and_eq_true] at check
  simpa only [List.any_eq_true,beq_iff_eq] using List.all_eq_true.mp check.1.1.1.1.2 k (List.mem_finRange k)

theorem geo_descriptor (p:Fin 9×Fin 9) (hp:p∈coordinates):∃ a∈axes0,a.primitive=.geo p.1 p.2:=by
  have check:=plain_geometry
  simp only [plainGeometry,Bool.and_eq_true] at check
  simpa only [List.any_eq_true,beq_iff_eq] using List.all_eq_true.mp check.1.1.1.2 p hp

theorem key_in_range (v:Weights) (k width t:Nat) (fit:v.all (fun d=>d<(width:Int))=true) (sel:key v k=some t):
    t<width:=by
  cases h:v[k]? with
  | none=>simp [key,h] at sel
  | some d=>
    have ix:k<v.size:=by by_contra fail;simp [Array.getElem?_eq_none_iff.mpr (by omega:v.size≤k)] at h
    have value:v[k]=d:=Option.some.inj ((getElem?_pos v k ix).symm.trans h)
    have cap:d<(width:Int):=value▸decide_eq_true_eq.mp (Array.all_eq_true.mp fit k ix)
    by_cases non:d<0
    · simp [key,h,non] at sel
    · have eq:d.toNat=t:=by simpa [key,h,non] using sel
      omega

theorem plain_owner_unique (a b:Axis) (ha:a∈axes0) (hb:b∈axes0) {j k:Nat}
    (hj:j<a.width) (hk:k<b.width) (same:a.offset+j=b.offset+k):a.primitive=b.primitive:=by
  have p:=plain_coordinate a ha hj
  rw [same,plain_coordinate b hb hk] at p
  exact (Option.some.inj p).symm
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_geometry
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_coordinate
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.base_descriptor
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geo_descriptor
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.key_in_range
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_owner_unique
