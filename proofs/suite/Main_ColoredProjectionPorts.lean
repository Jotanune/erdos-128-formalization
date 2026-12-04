import Main_ColoredPrimaryMoments
import Main_ColoredSampledBases
import Main_ColoredProjectionInstances
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

deriving instance DecidableEq for Axis

def prefixFive:Axis:=⟨.base 9,2680,212,6⟩
def prefixFour:Axis:=⟨.base 0,2624,56,30⟩
theorem prefix_descriptors:prefixFive∈axes0 ∧ prefixFour∈axes0:=by decide +kernel

theorem prefix_five_cap {k:Nat} (a:ColourData 5) (got:prefixOwner 1 a=some k):k<212:=by
  have fit:=plain_axis prefixFive prefix_descriptors.1
  change (_ && _ && ((baseAtlas.rows[1]?).map (fun row=>row.all (fun d=>d<(212:Int)))).getD false)=true at fit
  cases h:baseAtlas.rows[1]? with
  | none=>simp [prefixOwner,h] at got
  | some vs=>
    have set_:key vs (flagCode a)=some k:=by simpa [prefixOwner,h] using got
    apply key_in_range vs _ _ _ _ set_
    simp only [h,Option.map_some,Option.getD_some,Bool.and_eq_true] at fit
    exact fit.2

theorem prefix_four_cap {k:Nat} (a:ColourData 4) (got:prefixOwner 0 a=some k):k<56:=by
  have fit:=plain_axis prefixFour prefix_descriptors.2
  change (_ && _ && ((baseAtlas.rows[0]?).map (fun row=>row.all (fun d=>d<(56:Int)))).getD false)=true at fit
  cases h:baseAtlas.rows[0]? with
  | none=>simp [prefixOwner,h] at got
  | some vs=>
    have set_:key vs (flagCode a)=some k:=by simpa [prefixOwner,h] using got
    apply key_in_range vs _ _ _ _ set_
    simp only [h,Option.map_some,Option.getD_some,Bool.and_eq_true] at fit
    exact fit.2

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem CutInstance.prefix_five (h:CutInstance i E S w x z L) (u:Fin 5→I):
    ∃ k:Fin 212,prefixOwner 1 (observation E S u)=some k.val:=by
  let H:=levelMark (matrixOf E) w S (2/5)
  have tf:=Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree
  obtain ⟨k,_,_,found⟩:=projection_owner_5 (auxObservation E S H u)
      (legal_aux_observation E h.symmetry h.loopless h.triangleFree S H (Finset.filter_subset _ _) u)
      (physical_core_mask E tf w h.probability S (h.mass.symm▸h.mass_bounds.1) u)
  exact ⟨⟨_,prefix_five_cap _ found⟩,found⟩

theorem CutInstance.prefix_four (h:CutInstance i E S w x z L) (u:Fin 4→I):
    ∃ k:Fin 56,prefixOwner 0 (observation E S u)=some k.val:=by
  obtain ⟨k,_,_,found⟩:=projection_owner_4 (auxObservation E S ∅ u)
      (legal_aux_observation E h.symmetry h.loopless h.triangleFree S ∅ (Finset.empty_subset _) u)
  exact ⟨⟨_,prefix_four_cap _ found⟩,found⟩

theorem CutInstance.projection_frequencies (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true):
    let H:Fin 23715→ℝ:=surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col
    (∀ j:Fin 212,extendedField H (2680+j.val)/6=average (sample w 5)
      (fun u=>if prefixOwner 1 (observation E S u)=some j.val then (1:ℝ) else 0)) ∧
    ∀ j:Fin 56,extendedField H (2624+j.val)/30=average (sample w 4)
      (fun u=>if prefixOwner 0 (observation E S u)=some j.val then (1:ℝ) else 0):=by
  intro H
  constructor
  · intro j
    let pay (u:Fin 5→I):ℝ:=if prefixOwner 1 (observation E S u)=some j.val then 1 else 0
    have havePay:=h.base_port_price col check prefixFive prefix_descriptors.1 j.val j.isLt 9 rfl
    have point (u:Fin 6→I):flagGate baseAtlas 9 j (observation E S u)*(baseValue 9 (observation E S u):ℝ)/80000=pay (dropSite u):=by
      rw [gate_five E S (9:Fin 28) (by unfold firstFive;decide +kernel)]
      change pay (dropSite u)*(80000:ℝ)/80000=pay (dropSite u)
      ring
    simp_rw [point] at havePay
    exact havePay.trans (drop_last_draw w h.probability 5 pay)
  · intro j
    let pay (u:Fin 4→I):ℝ:=if prefixOwner 0 (observation E S u)=some j.val then 1 else 0
    have havePay:=h.base_port_price col check prefixFour prefix_descriptors.2 j.val j.isLt 0 rfl
    have point (u:Fin 6→I):flagGate baseAtlas 0 j (observation E S u)*(baseValue 0 (observation E S u):ℝ)/80000=pay (dropSite (dropSite u)):=by
      rw [gate_four E S (0:Fin 28) (by unfold firstFour;decide +kernel)]
      change pay (dropSite (dropSite u))*(80000:ℝ)/80000=pay (dropSite (dropSite u))
      ring
    simp_rw [point] at havePay
    exact (havePay.trans (drop_last_draw w h.probability 5 (fun v=>pay (dropSite v)))).trans (drop_last_draw w h.probability 4 pay)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.prefix_descriptors
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.prefix_five_cap
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.prefix_four_cap
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.prefix_five
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.prefix_four
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.projection_frequencies
