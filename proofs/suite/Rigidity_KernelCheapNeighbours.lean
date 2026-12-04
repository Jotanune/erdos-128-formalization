import Rigidity_KernelBalancedSlice
import Rigidity_KernelInitialFloor

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def lowRegion (μ : Measure X) (W : X × X → ℝ) (A : Set X) :=
  Aᶜ ∩ {y | degree (μ.restrict A) W y < 1/5}
def cheapShore (μ : Measure X) (W : X × X → ℝ) (A : Set X) :=
  Aᶜ ∩ {y | degree (μ.restrict A) W y ≤ 1/5}

theorem independent_purchase_equality (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (A E : MeasSet X) (ia : stableSet μ W A.val) (ie : stableSet μ W E.val) (sep : Disjoint A.val E.val)
    (ma : μ.real A.val=2/5) (m : 1/10≤μ.real E.val) (beta : 1/50≤kernelBeta μ W)
    (cap : ∀ᵐ y ∂(μ.restrict E.val), degree (μ.restrict A.val) W y ≤ 1/5) :
    ∀ᵐ y ∂(μ.restrict E.val),degree (μ.restrict A.val) W y=1/5 := by
  let f := μ.real E.val
  let p := (1/10)/f
  have pos : 0<f := by change 0<μ.real E.val;linarith
  have po : 0<p := div_pos (by norm_num) pos
  have amount : p*μ.real E.val=1/10 := div_mul_cancel₀ _ pos.ne'
  have one : p≤1 := (div_le_one pos).mpr m
  have bill := single_bill μ hm hw sy A E sep ie po.le one (by rw [ma,amount];norm_num)
  rw [rectangle_independent μ ia,rectangle_reverse μ sy E.val A.val,rectangle_rows μ hm hw] at bill
  let ν := μ.restrict E.val
  let g := degree (μ.restrict A.val) W
  have ig : Integrable g ν := bounded_integrable ν (measurable_degree _ hm) (degree_range _ hm hw)
  have up := integral_mono_ae ig (integrable_const (1/5:ℝ)) cap
  have h : (∫ y,g y ∂ν)=μ.real E.val*(1/5) := by
    refine le_antisymm (by simpa [ν,measureReal_restrict_apply_univ] using up) ?_
    apply le_of_mul_le_mul_left (a := p) _ po
    change 1/50≤kernelBeta μ W at beta
    change kernelBeta μ W ≤ 0/2+p*(∫ y,g y ∂ν) at bill
    linarith only [amount,bill,beta]
  have int : Integrable (fun y => 1/5-g y) ν := (integrable_const _).sub ig
  have z : (∫ y,1/5-g y ∂ν)=0 := by
    rw [integral_sub (integrable_const _) ig,integral_const,smul_eq_mul,h]
    simp [ν,measureReal_restrict_apply_univ]
  have ae := (integral_eq_zero_iff_of_nonneg_ae (cap.mono fun _ hy => sub_nonneg.mpr hy) int).mp z
  exact ae.mono fun _ v => (sub_eq_zero.mp v).symm

theorem low_neighbour_test (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0) (bin : ∀ z,W z=0 ∨ W z=1)
    (A : MeasSet X) (ia : stableSet μ W A.val) (ma : μ.real A.val=2/5) (beta : 1/50≤kernelBeta μ W) :
    ∀ᵐ x ∂μ, 0<degree (μ.restrict (lowRegion μ W A.val)) W x →
      degree (μ.restrict (cheapShore μ W A.val)) W x < 1/10 := by
  let L := lowRegion μ W A.val
  let C := cheapShore μ W A.val
  let g := degree (μ.restrict A.val) W
  have gc := measurable_degree (μ.restrict A.val) hm
  have cm : MeasurableSet C := A.property.compl.inter (measurableSet_le gc measurable_const)
  have lc : L ⊆ C := fun y h => ⟨h.1,(show g y<1/5 from h.2).le⟩
  filter_upwards [neighbours_stable μ hm hw ht] with x nx
  let N := neighbours W x
  let E : MeasSet X := ⟨N ∩ C, nx.1.inter cm⟩
  have mass (S : Set X) : degree (μ.restrict S) W x=μ.real (N ∩ S) := by
    rw [neighbour_mass _ hm bin,measureReal_restrict_apply nx.1]
  intro low
  by_contra! h
  have m : 1/10≤μ.real E.val := h.trans_eq (mass C)
  have cap : ∀ᵐ y ∂(μ.restrict E.val),g y≤1/5 := (ae_restrict_mem E.property).mono fun _ e => e.2.2
  have eq := independent_purchase_equality μ hm hw sy A E ia (stable_subset μ nx E.property inter_subset_left)
    (disjoint_left.mpr fun _ a e => e.2.1 a) ma m beta cap
  have off : ∀ᵐ y ∂μ,y ∉ N ∩ L := ((ae_restrict_iff' E.property).mp eq).mono fun y ey l =>
    (ne_of_lt l.2.2) (ey ⟨l.1,lc l.2⟩)
  have zero : μ (N ∩ L)=0 := by simpa [ae_iff] using off
  rw [mass L,Measure.real,zero,ENNReal.toReal_zero] at low
  exact lt_irrefl _ low

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.independent_purchase_equality
#print axioms SparseHalfSuite.Graphon.low_neighbour_test

