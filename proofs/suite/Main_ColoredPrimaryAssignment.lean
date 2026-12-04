import Main_ColoredPrimaryOwners
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def flagWord (a:ColourSix) (n:Fin 28):Nat:=
  let f4:=cutDown a first4
  let f5:=cutDown a first5
  let f2:=cutDown a shift2
  (![f4,f5,f5,f4,f4,f4,f4,f4,f2]:Fin 9→Nat) (baseFlags n)

theorem base_flag_cap (r:Fin 28) (a:Axis) (valid:a∈axes0) (name:a.primitive=.base r)
    (v:ColourSix) (j:Nat) (sel:baseAtlas.selectedFlag v r=some j):
    baseAtlas.starts[r.val]?=some a.offset ∧ j<a.width:=by
  have fit:=plain_axis a valid
  simp only [plainAxisFits,name,Bool.and_eq_true,beq_iff_eq] at fit
  refine ⟨fit.1.1,?_⟩
  cases t:baseAtlas.rows[(baseFlags r).val]? with
  | none=>simp [BaseAtlas.selectedFlag,t] at sel
  | some xs=>
    have h:key xs (flagWord v r)=some j:=by simpa only [BaseAtlas.selectedFlag,flagWord,t,Option.bind_some] using sel
    exact key_in_range xs _ _ j (by simpa only [t,Option.map_some,Option.getD_some] using fit.2) h

theorem base_owns (r:Fin 28) (v:ColourSix) (j:Nat) (sel:baseAtlas.selectedRow v r=some j):
    ownerAxis axes0 j=some (.base r):=by
  obtain ⟨a,ok,name⟩:=base_descriptor r
  cases tag:baseAtlas.selectedFlag v r with
  | none=>simp [BaseAtlas.selectedRow,tag] at sel
  | some k=>
    obtain ⟨off,inside⟩:=base_flag_cap r a ok name v k tag
    have eq:a.offset+k=j:=by simpa [BaseAtlas.selectedRow,tag,off,pure,bind] using sel
    rw [←eq,plain_coordinate a ok inside,name]

theorem geo_owns (p:Fin 9×Fin 9) (hp:p∈coordinates) (v:ColourSix) (j:Nat) (sel:geoAtlas.selectedRow v p=some j):
    ownerAxis axes0 j=some (.geo p.1 p.2):=by
  obtain ⟨a,ok,name⟩:=geo_descriptor p hp
  have fit:=plain_axis a ok
  simp only [plainAxisFits,name,Bool.and_eq_true,beq_iff_eq] at fit
  let idx:=pairTag (v.1 4) (v.1 5) (v.2 4 5)
  have size:idx<6:=by unfold idx;cases h:v.1 4 <;> cases t:v.1 5 <;> cases u:v.2 4 5 <;> decide
  have inside:idx<a.width:=fit.1.1.2.symm▸size
  have eq:a.offset+idx=j:=by simpa [GeoAtlas.selectedRow,fit.1.1.1,idx,pure,bind] using sel
  rw [←eq,plain_coordinate a ok inside,name]

theorem ordinary_owns (a:Nat×OrdinaryPrimitive) (used:a∈ordinaryAtlas.rows):
    ownerAxis axes0 a.1=some (.simple a.2):=by
  have check:=plain_geometry
  simp only [plainGeometry,Bool.and_eq_true] at check
  exact beq_iff_eq.mp (List.all_eq_true.mp check.1.1.2 a used)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.base_flag_cap
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.base_owns
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geo_owns
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordinary_owns
