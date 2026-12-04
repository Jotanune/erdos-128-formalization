import Main_ColoredMarkDescriptors
import Main_ColoredFrozenContext
import Main_ColoredMarkedFieldLaw
import Main_ColoredLinearAssembly
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger PentagonGluing

noncomputable def rawField {K:Type} [Fintype K] (π:V K) (col:K→Column) {n:Nat} (j:Fin n):ℝ:=
  average π (fun k=>(incidence j (col k):ℝ))

theorem mark_primitive_price (π:V (Fin 5927)) (col:Fin 5927→Column)
    (check:∀ k,markedAtlas.matches (col k) (archive.marked k)=true) {j:Nat} {p:MarkPrice} {d:Int}
    (jv:j<25) (ok:j<markedAtlas.factors.size) (nz:j≠0)
    (entry:(j,some p)∈markedAtlas.rows) (divisor:atW markedAtlas.factors j*d=14400000):
    extendedField (rawField π col (n:=25)) j/(d:ℝ)=
      average π (fun k=>markedMean (markPrimitiveField (some p)) (archive.marked k)):=by
  simp only [extendedField,jv,dif_pos,rawField]
  have pay k:=marked_field_price markedAtlas (archive.marked k) (col k) j (some p) d (check k) ok nz entry
    mark_descriptors.1 divisor
  simp_rw [←pay]
  simp only [div_eq_mul_inv,mul_comm _ (d:ℝ)⁻¹,avg_scale]

theorem CutInstance.marked_ledger {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (col:Fin 5927→Column)
    (check:∀ k,markedAtlas.matches (col k) (archive.marked k)=true) (f:Formula) (used:f∈assignedMarks i) (j:Nat)
    (scope:∀ a∈nonzeroAxes axes1 i f,j<a.width):
    0≤formulaBill (rawField (typeMass (sample w 6) (drawType E S w)) col (n:=25)) axes1 i f j:=by
  obtain ⟨k,a,rfl,sel,weight,width,nz,jv,ok,entry,divisor⟩:=mark_description i f used
  have bound:=scope a (by simp [sel])
  have zero:j=0:=by omega
  subst j
  simp only [formulaBill,sel,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.add_zero,weight]
  rw [mark_primitive_price _ col check jv ok nz entry divisor,(mark_sign k).1,(mark_sign k).2]
  exact h.marked k used
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_primitive_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.marked_ledger
