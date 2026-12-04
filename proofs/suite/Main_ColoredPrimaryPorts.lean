import Main_ColoredIsolatedPorts
import Main_ColoredPhysicalGates
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

theorem base_port (v:ColourSix) (a:Axis) (ha:a∈axes0) (r:Fin 28) (kind:a.primitive=.base r)
    (j:Nat) (fit:j<a.width):incidence (a.offset+j) (primaryLabel v)=
    (if baseAtlas.selectedFlag v r=some j then baseValue r v else 0):=by
  let k:=a.offset+j
  have own:ownerAxis axes0 k=some (.base r):=(plain_coordinate a ha fit).trans (congrArg some kind)
  have no:0≠k:=fun eq=>by rw [←eq,scalar_owner] at own;cases own
  have cap:=plain_axis a ha
  simp only [plainAxisFits,kind,Bool.and_eq_true,beq_iff_eq] at cap
  change incidence k (primaryLabel v)=_
  rw [primaryLabel,incidence_append,incidence_append,ordinary_parts,if_neg no,
    geos_off v k (.base r) own (by simp),simples_off v k (.base r) own (by simp),base_selected]
  have sole (t:Fin 28) (_:t∈List.finRange 28) (sel:baseAtlas.selectedRow v t=some k):t=r:=by
    exact Primitive.base.inj (Option.some.inj ((base_owns t v k sel).symm.trans own))
  rw [selected_one _ _ _ k r (List.mem_finRange r) (List.nodup_finRange _) sole]
  cases h:baseAtlas.selectedFlag v r <;> simp [BaseAtlas.selectedRow,h,cap.1.1,k]

theorem geo_port (v:ColourSix) (a:Axis) (ha:a∈axes0) (p:Fin 9×Fin 9)
    (included:p∈coordinates) (kind:a.primitive=.geo p.1 p.2) (j:Nat) (fit:j<a.width):
    incidence (a.offset+j) (primaryLabel v)=
      (if pairTag (v.1 4) (v.1 5) (v.2 4 5)=j then geoInteger v p else 0):=by
  let k:=a.offset+j
  have own:ownerAxis axes0 k=some (.geo p.1 p.2):=(plain_coordinate a ha fit).trans (congrArg some kind)
  have no:0≠k:=fun eq=>by rw [←eq,scalar_owner] at own;cases own
  have cap:=plain_axis a ha
  simp only [plainAxisFits,kind,Bool.and_eq_true,beq_iff_eq] at cap
  change incidence k (primaryLabel v)=_
  rw [primaryLabel,incidence_append,incidence_append,ordinary_parts,if_neg no,
    bases_off v k (.geo p.1 p.2) own (by simp),simples_off v k (.geo p.1 p.2) own (by simp),geo_selected]
  have sole (q:Fin 9×Fin 9) (hq:q∈coordinates) (sel:geoAtlas.selectedRow v q=some k):q=p:=by
    have same:=Primitive.geo.inj (Option.some.inj ((geo_owns q hq v k sel).symm.trans own))
    exact Prod.ext same.1 same.2
  rw [selected_one _ _ _ k p included (by decide +kernel : coordinates.Nodup) sole]
  simp [GeoAtlas.selectedRow,cap.1.1.1,k]

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.base_port
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geo_port
