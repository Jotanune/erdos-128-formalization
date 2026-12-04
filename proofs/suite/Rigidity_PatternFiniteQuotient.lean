import Rigidity_PatternLiveModel
import Rigidity_KernelIndependence
import Rigidity_PatternPatchCases
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

theorem BinaryStep.quotient_laws (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0) {d : ℝ} (degreeLaw : ∀ᵐ x ∂μ,degree μ W x=d)
    (S : BinaryStep μ W) (live : ∀ i,0<μ (block S.tag i)) :
    let A : M S.Sites:=fun i j=>if S.adj i j then 1 else 0
    let w:=partMass μ S.tag
    R4Sphere.TF A ∧ capacities w ∧ (∀ i,0<w i) ∧ (∀ i,row A w i=d) ∧ kernelBeta μ W=beta A w ∧
      ∀ K : Finset S.Sites,(∀ i∈K,∀ j∈K,A i j=0) → (∑ i∈K,w i)≤kernelAlpha μ W := by
  classical
  intro A w
  let c:=S.tag
  letI : MeasurableSpace S.Sites:=⊤
  have meas : Measurable c := measurable_to_countable' S.measurableBlock
  have model : ∀ᵐ p ∂(μ.prod μ),W p=A (c p.1) (c p.2) := S.model
  have swap:=(Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae model
  have symmetric : symm A := all_positive_pairs μ c live (Measure.ae_ae_of_ae_prod
    ((model.and (sy.and swap)).mono (fun _ ⟨a,b,c⟩=>a.symm.trans (b.trans c))))
  have rowModel:=Measure.ae_ae_of_ae_prod model
  have thirds:=Measure.ae_ae_of_ae_prod (disjoint_neighbors μ wm wb triangle)
  have no : ∀ i j k,0<A i j → ¬(0<A i k ∧ 0<A j k) := by
    apply all_positive_pairs μ c live (P:=fun i j=>∀ k,0<A i j → ¬(0<A i k ∧ 0<A j k))
    filter_upwards [rowModel,thirds] with x rx tr
    filter_upwards [rx,tr,rowModel] with y eq good ry
    apply all_positive_labels μ c live (P:=fun k=>0<A (c x) (c y) → ¬(0<A (c x) k ∧ 0<A (c y) k))
    by_cases e : 0<W (x,y)
    · filter_upwards [rx,ry,good e] with z zx zy no
      rw [←zx,←zy];exact fun _=>no
    · exact Eventually.of_forall (fun _ edge=>False.elim (e (eq ▸ edge)))
  have bit i j : A i j=0 ∨ A i j=1 := by cases b : S.adj i j <;> simp [A,b]
  have graph : R4Sphere.TF A := by
    refine ⟨symmetric,bit,?_,?_⟩
    · intro i;rcases bit i i with z|o
      · exact z
      · have p : 0<A i i := o ▸ zero_lt_one
        exact False.elim (no i i i p ⟨p,p⟩)
    · intro i j k;rcases bit i j with ij|ij
      · simp [ij]
      rcases bit i k with ik|ik
      · simp [symmetric k i,ik]
      rcases bit j k with jk|jk
      · simp [jk]
      · exact False.elim (no i j k (ij ▸ zero_lt_one) ⟨ik ▸ zero_lt_one,jk ▸ zero_lt_one⟩)
  have summ:=finite_label_integral μ c S.measurableBlock (fun _=>1)
  have cap : capacities w := ⟨fun _=>measureReal_nonneg,by simpa [w,c] using summ.symm⟩
  have deg:=(finite_model_moments μ c S.measurableBlock A model).1
  refine ⟨graph,cap,fun i=>ENNReal.toReal_pos (ne_of_gt (live i)) (measure_ne_top μ _),
    all_positive_labels μ c live ((deg.and degreeLaw).mono (fun _ ⟨a,b⟩=>a.symm.trans b)),complete_kernel μ c meas A model,?_⟩
  intro K h;obtain ⟨H,st,sz⟩:=lift_independent μ c S.measurableBlock (A:=A) model K h
  exact sz ▸ independent_le_alpha μ st

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.BinaryStep.quotient_laws
