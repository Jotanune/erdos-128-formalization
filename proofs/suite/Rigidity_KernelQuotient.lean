import Rigidity_KernelFiniteLaws
import Rigidity_KernelTwinModel

open MeasureTheory Set Filter R3Spectral Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

structure UniformKernelQuotient (μ : Measure X) (W : X×X→ℝ) (D c : ℝ) where
  sites : Type
  [finiteSites : Fintype sites]
  label : X→sites
  adj : M sites
  measurableBlock : ∀ i, MeasurableSet (block label i)
  mass : ∀ i, partMass μ label i = (D^2-c*(1-D))/(D-c)
  positive : ∀ i,0<partMass μ label i
  normalized : capacities (partMass μ label)
  binary : ∀ i j, adj i j=0 ∨ adj i j=1
  symmetric : symm adj
  diagonal : ∀ i,adj i i=0
  triangle : ∀ i j k,adj i j*adj j k*adj k i=0
  regular : ∀ i,row adj (partMass μ label) i=D
  nonedge : ∀ i j,i≠j → adj i j=0 → Twins.codeg adj (partMass μ label) i j=c
  model : ∀ᵐ p ∂(μ.prod μ), W p=adj (label p.1) (label p.2)
  minimum : kernelBeta μ W=beta adj (partMass μ label)

attribute [instance] UniformKernelQuotient.finiteSites

theorem zero_defect_quotient (μ : Measure X) [IsProbabilityMeasure μ] [IsSeparable μ]
    {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) {c D : ℝ} (c0 : 0<c) (cD : c<D) (D1 : D<1/2)
    (reg : (∫ x,(degree μ W x-D)^2 ∂μ)=0)
    (cod : (∫ p,codegreeError μ W c D p ∂(μ.prod μ))=0)
    (tri : (∫ p,triangleTerm W p ∂((μ.prod μ).prod μ))=0) :
    Nonempty (UniformKernelQuotient μ W D c) := by
  classical
  let r := sectionTrace μ (measurable_edges hm)
  let P := positiveRows μ r
  obtain ⟨fin,m0,idx,B,meas,mass,tag,binary,model⟩ := finite_twin_model μ hm hw sy c0 cD D1 reg cod tri
  letI : Fintype P := fin.fintype
  letI : MeasurableSpace P := ⊤
  have mi : Measurable idx := measurable_to_countable' fun i=>meas i
  have pos i : 0<μ (block idx i) := by
    apply pos_iff_ne_zero.mpr;intro zero
    have z := (measureReal_eq_zero_iff (measure_ne_top μ (block idx i))).mpr zero
    exact (ne_of_gt m0) ((mass i).symm.trans z)
  obtain ⟨degs,pairs⟩ := defects_vanish μ hm hw c0 cD D1 reg cod tri
  have twin := (twin_row_law μ hm c0 cD degs pairs).2
  have ids : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,idx x=idx y ↔ commonDegree μ W (x,y)=D := by
    filter_upwards [twin,tag] with x tx hx
    filter_upwards [tx,tag] with y pair hy
    exact Subtype.ext_iff.trans (by rw [hx,hy];exact pair)
  obtain ⟨sym,cap,live,regular,same,clauses⟩ := finite_pair_laws μ idx meas pos B model sy degs pairs ids
  have nn i j : 0≤B i j := (binary i j).elim (fun h=>h.ge) (fun h=>by linarith)
  refine ⟨⟨P,idx,B,meas,mass,live,cap,binary,sym,?_,?_,regular,?_,model,complete_kernel μ idx mi B model⟩⟩
  · intro i
    rcases clauses i i with ⟨z,_⟩|⟨_,bad⟩
    · exact z
    · have h := (same i i).mp rfl;linarith
  · intro i j k
    rcases clauses i j with ⟨z,_⟩|⟨o,zero⟩
    · simp [z]
    · have zk := (sum_eq_zero_iff_of_nonneg (fun a (_ : a∈Finset.univ) =>
        mul_nonneg (mul_nonneg (live a).le (nn i a)) (nn j a))).mp zero k (Finset.mem_univ k)
      rw [sym k i,o,one_mul];rcases mul_eq_zero.mp zk with left|right
      · exact mul_eq_zero_of_right _ ((mul_eq_zero.mp left).resolve_left (ne_of_gt (live k)))
      · simp [right]
  · intro i j ne miss
    rcases clauses i j with ⟨_,a|b⟩|⟨one,_⟩
    · exact a
    · exact (ne ((same i j).mpr b)).elim
    · linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.zero_defect_quotient
