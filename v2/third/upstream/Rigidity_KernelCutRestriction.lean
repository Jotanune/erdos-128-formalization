import Rigidity_KernelCheapNeighbours

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem cut_restriction (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (H : Set X) (hH : MeasurableSet H)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) :
    let ν := μ.restrict H
    (∀ᵐ p ∂(ν.prod ν),W p=W p.swap) ∧ (∫ p,triangleTerm W p ∂((ν.prod ν).prod ν))=0 ∧
      ∀ S,stableSet ν W S → ν.real S≤2/5 := by
  let ν := μ.restrict H
  have two : ν.prod ν=(μ.prod μ).restrict (H ×ˢ H) := Measure.prod_restrict _ _
  have three : (ν.prod ν).prod ν=((μ.prod μ).prod μ).restrict ((H ×ˢ H) ×ˢ H) := by
    rw [two];exact Measure.prod_restrict _ _
  have nn (p : (X × X) × X) : 0≤triangleTerm W p := mul_nonneg (mul_nonneg (hw _).1 (hw _).1) (hw _).1
  have z := (integral_eq_zero_iff_of_nonneg nn (triangle_integrable μ hm hw)).mp ht
  have restricted : triangleTerm W =ᵐ[(ν.prod ν).prod ν] 0 := three ▸ ae_restrict_of_ae z
  refine ⟨two ▸ ae_restrict_of_ae sy,(integral_congr_ae restricted).trans (integral_zero ..),?_⟩
  intro S s
  have independent := s.2
  rw [two] at independent
  have gate := (ae_restrict_iff' (hH.prod hH)).mp independent
  have orig : stableSet μ W (S ∩ H) := ⟨s.1.inter hH,gate.mono fun _ eq x y => eq ⟨x.2,y.2⟩ x.1 y.1⟩
  rw [measureReal_restrict_apply s.1]
  exact alpha _ orig

theorem trimmed_floor (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (bin : ∀ p,W p=0 ∨ W p=1) (A : MeasSet X) :
    let H := (lowRegion μ W A.val)ᶜ
    let ν := μ.restrict H
    ν.restrict A.val = μ.restrict A.val ∧
    ∀ᵐ x ∂(ν.restrict A.valᶜ), 1/5 ≤ (ν.restrict A.val).real (neighbours W x) := by
  let L := lowRegion μ W A.val
  let H := Lᶜ
  let ν := μ.restrict H
  have lm : MeasurableSet L := A.property.compl.inter (measurableSet_lt (measurable_degree _ hm) measurable_const)
  have incl : A.val ⊆ H := fun _ a l => l.1 a
  have same : ν.restrict A.val=μ.restrict A.val := by rw [Measure.restrict_restrict A.property,inter_eq_left.mpr incl]
  refine ⟨same,?_⟩
  rw [same,Measure.restrict_restrict A.property.compl]
  filter_upwards [ae_restrict_mem (A.property.compl.inter lm.compl)] with x hx
  rw [←neighbour_mass _ hm bin]
  exact not_lt.mp (fun h => hx.2 ⟨hx.1,h⟩)

theorem trimmed_independent (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (A : MeasSet X)
    (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5) (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) :
    let H := (lowRegion μ W A.val)ᶜ
    let ν := μ.restrict H
    stableSet ν W A.val ∧ ν.real A.val=2/5 ∧ (∀ᵐ p ∂(ν.prod ν),W p=W p.swap) ∧
      (∫ p,triangleTerm W p ∂((ν.prod ν).prod ν))=0 ∧ ∀ S,stableSet ν W S → ν.real S≤2/5 := by
  let H := (lowRegion μ W A.val)ᶜ
  have hmH : MeasurableSet H := (A.property.compl.inter (measurableSet_lt (measurable_degree _ hm) measurable_const)).compl
  have incl : A.val ⊆ H := fun _ a l => l.1 a
  have ma : (μ.restrict H).real A.val=2/5 := by rw [measureReal_restrict_apply ia.1,inter_eq_left.mpr incl,mass]
  have i : stableSet (μ.restrict H) W A.val := ⟨ia.1, by rw [Measure.prod_restrict];exact ae_restrict_of_ae ia.2⟩
  exact ⟨i,ma,cut_restriction μ hm hw sy ht H hmH alpha⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.cut_restriction
#print axioms SparseHalfSuite.Graphon.trimmed_floor
#print axioms SparseHalfSuite.Graphon.trimmed_independent

