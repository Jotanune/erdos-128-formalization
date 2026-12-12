import Rigidity_KernelSimpleBill

open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem three_bill (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z, W z ∈ Set.Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (B E F : MeasSet X) (be : Disjoint B.val E.val) (bf : Disjoint B.val F.val) (ef : Disjoint E.val F.val)
    (stable : stableSet μ W E.val) {p : ℝ} (p0 : 0≤p) (p1 : p≤1)
    (quota : μ.real B.val+μ.real E.val+p*μ.real F.val=1/2) :
    kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2 + rectangleBill μ W B.val E.val +
      p*(rectangleBill μ W B.val F.val + rectangleBill μ W E.val F.val) + p^2*rectangleBill μ W F.val F.val/2 := by
  let s : Fin 3 → MeasSet X := ![B,E,F]
  let u : Fin 3 → ℝ := ![1,1,p]
  have dis : Pairwise fun i j => Disjoint (s i).val (s j).val := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | exact be | exact bf | exact ef | exact be.symm | exact bf.symm | exact ef.symm
  have cap (i) : u i ∈ Set.Icc 0 1 := by fin_cases i;exact ⟨zero_le_one,le_rfl⟩;exact ⟨zero_le_one,le_rfl⟩;exact ⟨p0,p1⟩
  have m : ∑ i,u i*μ.real (s i).val=1/2 := by simpa [s,u,Fin.sum_univ_succ,add_assoc] using quota
  have h := beta_le_test μ (fun z => (hw z).1) (simple_physical μ s u dis cap m)
  rw [simple_cost μ hm hw] at h
  simp [s,u,Fin.sum_univ_succ,rectangle_independent μ stable,
    rectangle_reverse μ sy B.val E.val,rectangle_reverse μ sy B.val F.val,rectangle_reverse μ sy E.val F.val] at h
  linarith

theorem row_purchase (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Set.Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (B E F : MeasSet X) (be : Disjoint B.val E.val) (bf : Disjoint B.val F.val) (ef : Disjoint E.val F.val)
    (stable : stableSet μ W E.val)
    (upper : ∀ᵐ x ∂(μ.restrict F.val),degree (μ.restrict B.val) W x ≤ μ.real B.val/2)
    (room : 1/2-μ.real B.val-μ.real E.val ∈ Set.Icc 0 (μ.real F.val)) (pos : 0<μ.real F.val) :
    let b := μ.real B.val
    let e := μ.real E.val
    kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2 + rectangleBill μ W B.val E.val +
      (1/2-b-e)*(1/2+b+3*e)/4 := by
  let b := μ.real B.val
  let e := μ.real E.val
  let f := μ.real F.val
  let p := (1/2-b-e)/f
  have p0 : 0≤p := div_nonneg room.1 pos.le
  have p1 : p≤1 := (div_le_one pos).mpr room.2
  have paid : p*f=1/2-b-e := div_mul_cancel₀ _ pos.ne'
  have buy := three_bill μ hm hw sy B E F be bf ef stable p0 p1 (by change b+e+p*f=1/2;linarith)
  have bd : rectangleBill μ W B.val F.val ≤ (b/2)*f := by
    rw [rectangle_reverse μ sy F.val B.val,rectangle_rows μ hm hw]
    have h := integral_mono_ae (bounded_integrable (μ.restrict F.val) (measurable_degree _ hm)
      (degree_range (μ.restrict B.val) hm hw)) (integrable_const (b/2)) upper
    simpa [f,mul_comm,measureReal_restrict_apply_univ] using h
  have ed : rectangleBill μ W E.val F.val ≤ e*f := rectangle_cap μ hm hw _ _
  have md : rectangleBill μ W F.val F.val/2 ≤ f^2/4 := rectangle_mantel μ hm hw sy ht _
  have cross := mul_le_mul_of_nonneg_left (add_le_add bd ed) p0
  have diag := mul_le_mul_of_nonneg_left md (sq_nonneg p)
  change kernelBeta μ W ≤ _ + _ + (1/2-b-e)*(1/2+b+3*e)/4
  have budget : p*((b/2)*f+e*f) + p^2*(f^2/4) = (1/2-b-e)*(1/2+b+3*e)/4 := by
    calc
      _ = (p*f)*(b/2+e)+(p*f)^2/4 := by ring
      _ = _ := by rw [paid];ring
  linarith only [buy,cross,diag,budget]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_bill
#print axioms SparseHalfSuite.Graphon.row_purchase

