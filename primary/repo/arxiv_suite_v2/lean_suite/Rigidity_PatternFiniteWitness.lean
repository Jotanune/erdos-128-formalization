import Rigidity_PatternFiniteQuotient
import Rigidity_OccurrenceClass
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

/-- Every positive-surplus cover has a finite triangle-free quotient of the
same half cost, with a saturated six- or twelve-occurrence obstruction. -/
theorem finite_pattern_witness (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    {m : ℕ} (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (surplus : ∀ C : PatternTriangle J m,(∀ i,0<μ.real (C.part B i)) → 0<∑ i,C.slack μ W B i)
    (classification : RegulatedFourTargets) :
    ∃ (S : BinaryStep μ W) (n : ℕ) (tuple : Fin (3*n)→S.Sites),
      let A : M S.Sites:=fun i j=>if S.adj i j then 1 else 0
      let w:=partMass μ S.tag
      (n=2 ∨ n=4) ∧ (∀ i,(univ.filter (fun j=>S.adj (tuple j) i=true)).card=n) ∧
        R4Sphere.TF A ∧ capacities w ∧ (∀ i,0<w i) ∧ (∀ i,row A w i=1/3) ∧ kernelBeta μ W=beta A w := by
  classical
  obtain ⟨step⟩:=positive_pattern_step μ wm wb sy triangle (regular.mono (fun _ h=>h.trans alpha.symm)) B stable pos size cover surplus
  obtain ⟨S,live⟩:=step.live_model μ
  let E (i j : S.Sites):=S.adj i j=true
  let A:=matrixOf E
  let w:=partMass μ S.tag
  obtain ⟨graph,prob,positive,reg,cost,upper⟩:=S.quotient_laws μ wm wb sy triangle regular live
  have bit i j : A i j=(if S.adj i j then 1 else 0) := by rfl
  have sym : Symmetric E := by
    intro i j ij;have eq:=graph.symmetry i j;change S.adj i j=true at ij
    simp [ij] at eq;change S.adj j i=true;by_contra no;simp [no] at eq
  have irr : Irreflexive E := by
    intro i ii;have eq:=graph.diagonal i;change S.adj i i=true at ii;simp [ii] at eq
  have tf : TriangleFree E := by
    intro i j k ij jk ki;have eq:=graph.triangle i j k
    change S.adj i j=true at ij;change S.adj j k=true at jk;change S.adj k i=true at ki;simp [ij,jk,ki] at eq
  have high (K : Finset S.Sites) (ind : Independent E K) : value w K≤1/3 := by
    rw [←alpha];apply upper;intro i hi j hj
    have ne : S.adj i j≠true:=ind i hi j hj;simp [ne]
  obtain ⟨n,lim,t,exactly⟩:=finite_occurrence_witness classification sym irr tf w prob positive reg high
  exact ⟨S,n,t,lim,exactly,graph,prob,positive,reg,cost⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_pattern_witness
