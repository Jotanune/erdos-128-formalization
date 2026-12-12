import Rigidity_KernelNeighbourRows

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def neighbourCharge (μ : Measure X) (W : X × X → ℝ) (B D : Set X) (x : X) :=
  ∫ y in D,W (x,y)*degree (μ.restrict B) W y ∂μ

theorem charge_as_rectangle (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (B D : Set X) (x : X) :
    neighbourCharge μ W B D x = rectangleBill μ W B (D ∩ neighbours W x) := by
  rw [rectangle_reverse μ sy (D ∩ neighbours W x) B,rectangle_rows μ hm hw]
  unfold neighbourCharge
  let N := neighbours W x
  have hn : MeasurableSet N := measurable_prodMk_left (measurable_edges hm)
  rw [←setIntegral_indicator (s := D) hn]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases a : y ∈ N
  · have eq := (binary (x,y)).resolve_left (ne_of_gt a)
    simp [indicator_of_mem a,eq]
  · have eq := (binary (x,y)).resolve_right fun h => a (show 0<W (x,y) from h ▸ zero_lt_one)
    simp [indicator_of_notMem a,eq]

theorem charge_moment (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (B D : Set X) :
    (∫ x in B,neighbourCharge μ W B D x ∂μ) = ∫ y in D,(degree (μ.restrict B) W y)^2 ∂μ := by
  simpa only [neighbourCharge,pow_two] using weighted_rows μ hm hw sy B D (degree (μ.restrict B) W)
    (measurable_degree _ hm) (degree_range _ hm hw)

theorem purchased_rows (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (B D : MeasSet X) (dis : Disjoint B.val D.val)
    (large : 1/2-μ.real B.val < μ.real D.val)
    (capD : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict B.val) W y ≤ μ.real B.val/2) :
    ∀ᵐ x ∂μ, degree (μ.restrict D.val) W x ≤ 1/2-μ.real B.val →
      let b := μ.real B.val
      let e := degree (μ.restrict D.val) W x
      kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2 + neighbourCharge μ W B.val D.val x +
        (1/2-b-e)*(1/2+b+3*e)/4 := by
  filter_upwards [neighbours_stable μ hm hw ht] with x nx
  intro fits
  let E : MeasSet X := ⟨D.val ∩ neighbours W x,D.property.inter nx.1⟩
  let F : MeasSet X := ⟨D.val \ E.val,D.property.diff E.property⟩
  have mass : degree (μ.restrict D.val) W x = μ.real E.val := by
    rw [neighbour_mass _ hm binary,measureReal_restrict_apply nx.1,inter_comm]
  have fmass : μ.real F.val = μ.real D.val-μ.real E.val := measureReal_diff inter_subset_left E.property
  have non : 0 < μ.real F.val := by linarith
  have paid : 1/2-μ.real B.val-μ.real E.val ∈ Icc 0 (μ.real F.val) := ⟨by linarith, by linarith⟩
  have independent : stableSet μ W E.val := ⟨E.property,nx.2.mono fun _ h a b => h a.2 b.2⟩
  have upper : ∀ᵐ y ∂(μ.restrict F.val),degree (μ.restrict B.val) W y ≤ μ.real B.val/2 := by
    exact capD.filter_mono (ae_mono (Measure.restrict_mono_set μ diff_subset))
  have bill := row_purchase μ hm hw sy ht B E F (dis.mono_right inter_subset_left)
    (dis.mono_right diff_subset) (Set.disjoint_left.mpr fun _ e f => f.2 e) independent upper paid non
  rw [mass,charge_as_rectangle μ hm hw sy binary]
  exact bill

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.charge_as_rectangle
#print axioms SparseHalfSuite.Graphon.charge_moment
#print axioms SparseHalfSuite.Graphon.purchased_rows

