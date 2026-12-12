import Rigidity_KernelRowFamily

open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem single_bill (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Set.Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (B E : MeasSet X) (dis : Disjoint B.val E.val) (stable : stableSet μ W E.val)
    {p : ℝ} (p0 : 0≤p) (p1 : p≤1) (quota : μ.real B.val+p*μ.real E.val=1/2) :
    kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2+p*rectangleBill μ W B.val E.val := by
  let s : Fin 2 → MeasSet X := ![B,E]
  let u : Fin 2 → ℝ := ![1,p]
  have sep : Pairwise fun i j => Disjoint (s i).val (s j).val := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | exact dis | exact dis.symm
  have cap (i) : u i ∈ Set.Icc 0 1 := by fin_cases i; exact ⟨zero_le_one,le_rfl⟩;exact ⟨p0,p1⟩
  have sum : ∑ i,u i*μ.real (s i).val=1/2 := by simpa [s,u,Fin.sum_univ_succ] using quota
  have h := beta_le_test μ (fun z => (hw z).1) (simple_physical μ s u sep cap sum)
  rw [simple_cost μ hm hw] at h
  simp [s,u,Fin.sum_univ_succ,rectangle_independent μ stable,rectangle_reverse μ sy B.val E.val] at h
  linarith

theorem full_row (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Set.Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (B D : MeasSet X) (dis : Disjoint B.val D.val) (b0 : μ.real B.val<1/2)
    (capD : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict B.val) W y ≤ μ.real B.val/2)
    (many : ¬ ∀ᵐ x ∂(μ.restrict B.val),degree (μ.restrict D.val) W x ≤ 1/2-μ.real B.val) :
    kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2+(μ.real B.val/2)*(1/2-μ.real B.val) := by
  have good := ae_restrict_of_ae (s := B.val) (neighbours_stable μ hm hw ht)
  obtain ⟨x,nx,large⟩ := (show ∃ x,stableSet μ W (neighbours W x) ∧ 1/2-μ.real B.val < degree (μ.restrict D.val) W x from by
    by_contra! h
    exact many (good.mono fun x ok => h x ok))
  let E : MeasSet X := ⟨D.val ∩ neighbours W x,D.property.inter nx.1⟩
  have me : degree (μ.restrict D.val) W x = μ.real E.val := by
    rw [neighbour_mass _ hm binary,measureReal_restrict_apply nx.1,inter_comm]
  rw [me] at large
  let p := (1/2-μ.real B.val)/μ.real E.val
  have hp : 0<μ.real E.val := by linarith
  have non : 0≤p := div_nonneg (by linarith) hp.le
  have p1 : p≤1 := (div_le_one hp).mpr large.le
  have amount : p*μ.real E.val=1/2-μ.real B.val := div_mul_cancel₀ _ hp.ne'
  have ind : stableSet μ W E.val := ⟨E.property,nx.2.mono fun _ h a b => h a.2 b.2⟩
  have bound := single_bill μ hm hw sy B E (dis.mono_right inter_subset_left) ind non p1 (by linarith)
  have capE := capD.filter_mono (ae_mono (Measure.restrict_mono_set μ (show E.val ⊆ D.val from inter_subset_left)))
  have cmp := integral_mono_ae (bounded_integrable (μ.restrict E.val) (measurable_degree _ hm)
    (degree_range (μ.restrict B.val) hm hw)) (integrable_const _) capE
  have cross : rectangleBill μ W B.val E.val ≤ μ.real E.val*(μ.real B.val/2) := by
    rw [rectangle_reverse μ sy E.val B.val,rectangle_rows μ hm hw]
    simpa [measureReal_restrict_apply_univ] using cmp
  calc
    _ ≤ _ := bound
    _ ≤ rectangleBill μ W B.val B.val/2+p*(μ.real E.val*(μ.real B.val/2)) := by gcongr
    _ = _ := by rw [←mul_assoc,amount,mul_comm (1/2-μ.real B.val)]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.single_bill
#print axioms SparseHalfSuite.Graphon.full_row

