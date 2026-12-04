import Rigidity_RepairCost
import Rigidity_SampleDegrees
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

/-- Only ordinary finite cut approximants enter. Low-degree sites carry small
mass by a single rectangle test; replacing them by a good site leaves a
triangle-free graph and perturbs degree, independence and half cost by its mass. -/
theorem regular_third_graphon (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (targets : TargetClassification) (sample : FiniteCutApproximation)
    (compactness : KernelCutCompactness) (counting : StarBookCounting) {W : ℝ×ℝ→ℝ} (adm : AdmissibleKernel W)
    (reg : ∀ᵐ x ∂levelMeasure,degree levelMeasure W x=1/3) (alpha : kernelAlpha levelMeasure W=1/3) :
    kernelBeta levelMeasure W≤23/1152 := by
  classical
  by_contra! fail
  let β:=kernelBeta levelMeasure W
  let b:=(23/1152+β)/2
  have blo : 23/1152<b:=by dsimp [b,β];linarith
  have bhi : b<β:=by dsimp [b,β];linarith
  obtain ⟨η,ep,finite⟩:=finite_third_window classification catalogue targets compactness counting blo
  let h:=min (η/3) (min (1/4) ((β-b)/4))
  have hp : 0<h:=lt_min (by positivity) (lt_min (by norm_num) (by linarith))
  have fit : 2*h≤η:=by have z : h≤η/3:=min_le_left _ _;linarith
  have small : h≤1/4:=(min_le_right _ _).trans (min_le_left _ _)
  have margin : h≤(β-b)/4:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ,dp,ar⟩:=sample_alpha_radius adm (show kernelAlpha levelMeasure W<1/3+h by rw [alpha];linarith)
  let ε:=min δ (min (h^2) h)
  have eδ : ε≤δ:=min_le_left _ _
  have eh : ε≤h:=(min_le_right _ _).trans (min_le_right _ _)
  have es : ε≤h^2:=(min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨g,p,mp,cut⟩:=sample W adm ε (lt_min dp (lt_min (sq_pos_of_pos hp) hp))
  let w:=partMass levelMeasure p
  have hw : capacities w:=label_probability g p mp
  have high:=ar g p mp (fun s t sm tm=>(cut s t sm tm).trans eδ)
  let T:=univ.filter fun i=>row (matrixOf g.rel) w i<1/3-h
  have weak (i) (hi : i∈T) : row (matrixOf g.rel) w i≤1/3-h:=(mem_filter.mp hi).2.le
  have budget:=sample_light_sites adm reg g p mp cut T weak
  have q : value w T≤h:=by
    by_contra! hh
    nlinarith only [budget,es,mul_pos hp (sub_pos.mpr hh)] 
  have low (i) (hi : i∉T) : 1/3-h≤row (matrixOf g.rel) w i:=by
    by_contra! n;exact hi (mem_filter.mpr ⟨mem_univ _,n⟩)
  have good : ∃ r : g.Sites,r∉T:=by
    by_contra! no
    have eq : T=(Finset.univ : Finset g.Sites):=Finset.eq_univ_of_forall (fun i=>no i)
    have total : value w T=1:=by rw [eq];exact hw.2
    linarith only [q,total,small]
  obtain ⟨r,safe⟩:=good
  let G:=g.cloneSites (fun i=>if i∈T then r else i)
  have degrees:=repair_site_degrees g w hw T r safe low
  have independent:=repair_site_independence g w hw T r high
  have cheap:=finite G w hw (fun i=>(by linarith only [q,fit] : 1/3-η≤1/3-h-value w T).trans (degrees i))
    (fun s ind=>(independent s ind).trans (by linarith only [q,fit]))
  have old:=repair_site_cost g w hw T r
  change beta (matrixOf g.rel) w≤beta (matrixOf G.rel) w+value w T/2 at old
  have close:=(abs_le.mp (beta_cut_bound levelMeasure (g.step_meas mp) adm.meas (g.step_range p) adm.range cut)).2
  rw [complete_kernel levelMeasure p mp (matrixOf g.rel) (show g.step p=ᵐ[levelMeasure.prod levelMeasure] _ from .rfl)] at close
  change β-beta (matrixOf g.rel) w≤ε/2 at close
  linarith only [old,cheap,close,q,eh,margin,bhi]

theorem unrestricted_third_window (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (targets : TargetClassification) (sample : FiniteCutApproximation) (compactness : KernelCutCompactness)
    (counting : StarBookCounting) {b : ℝ} (strict : 23/1152<b) :
    ∃ η : ℝ,0<η ∧ ∀ U : ℝ×ℝ→ℝ, AdmissibleKernel U →
      (∀ᵐ x ∂levelMeasure,1/3-η≤degree levelMeasure U x) → kernelAlpha levelMeasure U≤1/3+η →
      kernelBeta levelMeasure U<b := by
  by_contra! h
  let middle:=(23/1152+b)/2
  have lo : 23/1152<middle:=by dsimp [middle];linarith
  have hi : middle<b:=by dsimp [middle];linarith
  obtain ⟨W,hw,rg,al,cost⟩:=third_limit_witness compactness counting (b:=middle) (by
    intro η ep;obtain ⟨U,hu,low,high,bad⟩:=h η ep
    exact ⟨U,hu,low,high,hi.trans_le bad⟩)
  exact lo.not_ge (cost.trans (regular_third_graphon classification catalogue targets sample compactness counting hw rg al))
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.regular_third_graphon
#print axioms SparseHalfSuite.Graphon.unrestricted_third_window
