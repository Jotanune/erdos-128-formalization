import Rigidity_RowPartition

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Countable I]

theorem constant_interfaces (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (idx : X→I) (mc : ∀ i, MeasurableSet (block idx i)) (pos : ∀ i,0<μ (block idx i))
    (g : I→X→ℝ) (mg : ∀ i,Measurable (g i)) (bin : ∀ i x,g i x=0 ∨ g i x=1)
    (rows : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W (x,y)=g (idx x) y) :
    ∃ B : I→I→ℝ, (∀ i j,B i j=0 ∨ B i j=1) ∧
      ∀ᵐ p ∂(μ.prod μ), W p=B (idx p.1) (idx p.2) := by
  classical
  have mix : Measurable (fun p : X×X=>g (idx p.1) p.2) := by
    intro U hU
    have e : (fun p : X×X=>g (idx p.1) p.2) ⁻¹' U = ⋃ i, block idx i ×ˢ (g i ⁻¹' U) := by
      ext p; simp [block]
    rw [e];exact MeasurableSet.iUnion (fun i=>(mc i).prod (mg i hU))
  have prod := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm mix)).mpr rows
  have swap := (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae prod
  have both : ∀ᵐ p ∂(μ.prod μ),g (idx p.1) p.2=g (idx p.2) p.1 :=
    (prod.and (sy.and swap)).mono fun _ ⟨a,b,c⟩=>a.symm.trans (b.trans c)
  have pick (i : I) : ∃ x, idx x=i ∧ ∀ᵐ y ∂μ,g i y=g (idx y) x := by
    by_contra ng
    have skip : ∀ᵐ x ∂μ,x∉block idx i := by
      filter_upwards [Measure.ae_ae_of_ae_prod both] with x hx mem
      exact ng ⟨x,mem,by change idx x=i at mem;simpa [mem] using hx⟩
    exact (ne_of_gt (pos i)) (by simpa [ae_iff] using skip)
  choose rep tag good using pick
  refine ⟨fun i j=>g j (rep i),fun i j=>bin j (rep i),?_⟩
  have a : ∀ᵐ y ∂μ,∀ i,g i y=g (idx y) (rep i) := ae_all_iff.mpr good
  filter_upwards [prod, (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae a] with p hp h
  exact hp.trans (h (idx p.1))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.constant_interfaces
