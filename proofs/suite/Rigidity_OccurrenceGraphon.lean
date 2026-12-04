import Rigidity_OccurrenceTransport
import Rigidity_PatternFiniteWitness
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

theorem BinaryStep.third_cost (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap) (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3) (step : BinaryStep μ W) :
    kernelBeta μ W≤23/1152 := by
  classical
  obtain ⟨S,live⟩:=step.live_model μ
  let E (i j : S.Sites):=S.adj i j=true
  let A:=matrixOf E
  let w:=partMass μ S.tag
  obtain ⟨graph,prob,pos,reg,cost,upper⟩:=S.quotient_laws μ wm wb sy triangle regular live
  have sym : Symmetric E := by
    intro i j ij;have eq:=graph.symmetry i j;change S.adj i j=true at ij
    simp [ij] at eq;change S.adj j i=true;by_contra no;simp [no] at eq
  have ir : Irreflexive E := by
    intro i ii;have eq:=graph.diagonal i;change S.adj i i=true at ii;simp [ii] at eq
  have tf : TriangleFree E := by
    intro i j k ij jk ki;have eq:=graph.triangle i j k
    change S.adj i j=true at ij;change S.adj j k=true at jk;change S.adj k i=true at ki;simp [ij,jk,ki] at eq
  have high (K : Finset S.Sites) (ind : Independent E K) : value w K≤1/3 := by
    rw [←alpha];apply upper;intro i hi j hj
    have ne : S.adj i j≠true:=ind i hi j hj;simp [ne]
  rw [cost];exact finite_regular_sites classification catalogue E sym ir tf w prob pos reg high

theorem positive_surplus_cost (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap) (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    {m : ℕ} (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (surplus : ∀ C : PatternTriangle J m,(∀ i,0<μ.real (C.part B i)) → 0<∑ i,C.slack μ W B i) :
    kernelBeta μ W≤23/1152 := by
  obtain ⟨S⟩:=positive_pattern_step μ wm wb sy triangle (regular.mono (fun _ h=>h.trans alpha.symm)) B stable pos size cover surplus
  exact S.third_cost classification catalogue μ wm wb sy triangle regular alpha
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.BinaryStep.third_cost
#print axioms SparseHalfSuite.Graphon.positive_surplus_cost
