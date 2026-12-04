import Main_ColoredProjectionAssembly
import Main_ColoredFrozenContext
import Main_ColoredProjectionCutLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem CutInstance.core_projection (h:CutInstance i E S w x z L) (fs:List CoreField) (t:LowerTable)
    (ok:smallTableCheck lower5 (by decide) fs CoreField.num (some t)=true)
    (weights prices tops:Weights) (mult common raw:Int) (off:Nat) (es:List Entry)
    (good:projectionWeights weights t.rowDiv prices mult common=true)
    (replay:projectionEntries off raw common tops t.owners t.cols prices=some es):
    0≤average (sample w 5) (fun u=>(atW tops ((prefixOwner 1 (observation E S u)).getD 0):ℝ)/common):=by
  let H:=levelMark (matrixOf E) w S (2/5)
  have tf:=Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree
  have cap:0<value w S:=h.mass.symm▸h.mass_bounds.1
  apply physical_projection E w h.probability S H lower5 (by decide) smaller_orbits.1 rank5 1 _ fs CoreField.num t ok _ weights prices tops
    mult common raw off es good replay
  · intro u
    exact projection_owner_5 (auxObservation E S H u)
      (legal_aux_observation E h.symmetry h.loopless h.triangleFree S H (Finset.filter_subset _ _) u)
      (physical_core_mask E tf w h.probability S cap u)
  · intro f _
    exact projected_core_prices E tf w h.probability S f

theorem CutInstance.cut_projection (h:CutInstance i E S w x z L) (fs:List SubcutField) (t:LowerTable)
    (ok:smallTableCheck lower4 (by decide) fs SubcutField.num (some t)=true)
    (weights prices tops:Weights) (mult common raw:Int) (off:Nat) (es:List Entry)
    (good:projectionWeights weights t.rowDiv prices mult common=true)
    (replay:projectionEntries off raw common tops t.owners t.cols prices=some es):
    0≤average (sample w 4) (fun u=>(atW tops ((prefixOwner 0 (observation E S u)).getD 0):ℝ)/common):=by
  have tf:=Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree
  obtain ⟨U,V,un,dis,_,fields⟩:=projection_cut_law E tf w h.probability S h.minimum i h.clipped h.mass h.mass_bounds.2.2
    h.mass_bounds.1 h.xHigh h.right h.bad h.bisection h.trisection h.bcl
  apply physical_projection E w h.probability S U lower4 (by decide) smaller_orbits.2.2.2.1 rank4 0 _ fs SubcutField.num t ok _
    weights prices tops mult common raw off es good replay
  · intro u
    exact projection_owner_4 (auxObservation E S U u) (legal_aux_observation E h.symmetry h.loopless h.triangleFree S U
      (shade_partition S U V un dis).1 u)
  · exact fun f _=>fields f
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.core_projection
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.cut_projection
