import Rigidity_KernelReserveCells

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem balanced_reserve (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (bin : ∀ p,W p=0 ∨ W p=1) (carve : exactSubmass μ)
    (A : MeasSet X) (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5)
    (low : ∀ᵐ x ∂(μ.restrict A.valᶜ),1/5 ≤ (μ.restrict A.val).real (neighbours W x))
    {t : ℝ} (t0 : 0<t) (fits : t ≤ μ.real univ-4/5) :
    ∃ U : MeasSet X,U.val ⊆ A.valᶜ ∧ μ.real U.val=t ∧ (∀ y ∈ U.val,degree (μ.restrict A.val) W y=1/5) ∧
      ∀ᵐ x ∂(μ.restrict A.val),degree (μ.restrict U.val) W x=t/2 := by
  classical
  let ν := μ.restrict A.valᶜ
  let r := sectionTrace (μ.restrict A.val) (measurable_edges hm)
  let F := flipTrace (μ.restrict A.val)
  let P := pairedRows ν r F
  have maxA : ∀ S,stableSet μ W S → μ.real S ≤ μ.real A.val := by simpa [mass] using alpha
  obtain ⟨S,e,count,pairs,order,dom⟩ := paired_model μ hm hw sy ht A.val ia mass maxA low
  letI : Countable S := count
  letI : DecidableEq S := Classical.decEq S
  let K := partitionLabel A.val r P e
  have hr := measurable_fibre (μ.restrict A.val) (measurable_edges hm)
  have hc := measurable_partition A.val A.property r hr P (measurable_paired_region ν hr F).2 e
  let u := fun j : S => fibreWeight ν r (e (.inl j)).val
  let v := fun j : S => fibreWeight ν r (e (.inr j)).val
  let B := fun i : S ⊕ S => (⟨block K (outsideLabel i),hc _⟩ : MeasSet X)
  have w := partition_weights μ A.val r hr P e
  rw [mass] at w
  have reserve := smaller_reserve μ hw K hc _ u v w dom alpha
  obtain ⟨z,zu,quota⟩ := balance_quota reserve.1 (fun i => (order i).1.le) t0 (fits.trans reserve.2)
  choose s sub rep m using fun j : S => inside_rep μ A.property (e (.inl j)).val
  have label (i) {y} (h : y ∈ (B i).val) : y ∈ A.valᶜ ∧ r y=(e i).val := by
    change y ∈ {x | partitionLabel A.val r P e x=outsideLabel i} at h
    rwa [partition_sides] at h
  have src (j) : (B (.inl j)).val ⊆ outsideFibre μ hm A.val (s j) :=
    fun y h => ⟨(label _ h).1,(label _ h).2.trans (rep j).symm⟩
  have dst (j) : (B (.inr j)).val ⊆ outsideFibre μ hm A.val (traceComplement A.property (s j)) := by
    intro y h
    have comp := (relative_flip μ A.property (s j)).trans ((congrArg F (rep j)).trans (pairs j).symm)
    exact ⟨(label _ h).1,(label _ h).2.trans comp.symm⟩
  have exactD (i) (y) (h : y ∈ (B i).val) : degree (μ.restrict A.val) W y=1/5 := by
    rw [neighbour_mass _ hm bin]
    change traceMass (μ.restrict A.val) (r y)=_
    rw [(label _ h).2];exact paired_trace_mass μ hm A.val mass low (e i).property
  have dis : Pairwise fun i j => Disjoint (B i).val (B j).val := by
    intro i j ij
    exact disjoint_left.mpr fun _ h k => ij (outside_injective (h.symm.trans k))
  have small (i) : μ.real (B (.inl i)).val=u i := congrFun w (smallLabel i)
  have big (i) : μ.real (B (.inr i)).val=v i := congrFun w (largeLabel i)
  exact select_pair_cells μ hm hw sy bin carve A.property B dis s src dst exactD z
    (fun j => (small j).symm ▸ zu j) (fun j => ⟨(zu j).1,((zu j).2.trans (order j).2.1).trans_eq (big j).symm⟩) quota

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.balanced_reserve

