import Rigidity_KernelReserveUnion

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Countable J]

/-- Cut equal portions from both classes of each complementary pair and take their
countable union. The degree into this union is constant on almost every core row. -/
theorem select_pair_cells (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (bin : ∀ p,W p=0 ∨ W p=1) (carve : exactSubmass μ) {A : Set X} (ha : MeasurableSet A)
    (B : J ⊕ J → MeasSet X) (dis : Pairwise fun i j => Disjoint (B i).val (B j).val)
    (s : J → MeasSet X)
    (src : ∀ j,(B (.inl j)).val ⊆ outsideFibre μ hm A (s j))
    (dst : ∀ j,(B (.inr j)).val ⊆ outsideFibre μ hm A (traceComplement ha (s j)))
    (exactD : ∀ i,∀ y ∈ (B i).val,degree (μ.restrict A) W y=1/5)
    (z : J → ℝ) (left : ∀ j,z j ∈ Icc 0 (μ.real (B (.inl j)).val))
    (right : ∀ j,z j ∈ Icc 0 (μ.real (B (.inr j)).val)) {t : ℝ} (quota : HasSum z (t/2)) :
    ∃ U : MeasSet X,U.val ⊆ Aᶜ ∧ μ.real U.val=t ∧ (∀ y ∈ U.val,degree (μ.restrict A) W y=1/5) ∧
      ∀ᵐ x ∂(μ.restrict A),degree (μ.restrict U.val) W x=t/2 := by
  classical
  choose L ls lm using fun j => carve (B (.inl j)) _ (left j)
  choose R rs rm using fun j => carve (B (.inr j)) _ (right j)
  let C := fun j => (⟨(L j).val ∪ (R j).val,(L j).property.union (R j).property⟩ : MeasSet X)
  have prices (j) := slice_pair μ hm hw sy bin ha (s j) (L j) (R j)
    ((dis (show Sum.inl j ≠ Sum.inr j from Sum.noConfusion)).mono (ls j) (rs j))
    ((ls j).trans (src j)) ((rs j).trans (dst j)) (lm j) (rm j)
  have apart : Pairwise fun i j => Disjoint (C i).val (C j).val := by
    intro i j ij
    have ll := (dis (show Sum.inl i ≠ Sum.inl j from fun eq => ij (Sum.inl.inj eq))).mono (ls i) (ls j)
    have rr := (dis (show Sum.inr i ≠ Sum.inr j from fun eq => ij (Sum.inr.inj eq))).mono (rs i) (rs j)
    have lr := (dis (show Sum.inl i ≠ Sum.inr j from Sum.noConfusion)).mono (ls i) (rs j)
    have rl := (dis (show Sum.inr i ≠ Sum.inl j from Sum.noConfusion)).mono (rs i) (ls j)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ll,lr⟩,disjoint_union_right.mpr ⟨rl,rr⟩⟩
  let U : MeasSet X := ⟨⋃ j,(C j).val,MeasurableSet.iUnion fun j => (C j).property⟩
  have two := balanced_union μ hm hw C apart quota (fun j => (prices j).1) (fun j => (prices j).2)
  refine ⟨U,?_,two.1,?_,two.2⟩
  · intro y h
    obtain ⟨j,l|r⟩ := mem_iUnion.mp h
    · exact (src j (ls j l)).1
    · exact (dst j (rs j r)).1
  · intro y h
    obtain ⟨j,l|r⟩ := mem_iUnion.mp h
    · exact exactD _ _ (ls j l)
    · exact exactD _ _ (rs j r)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.select_pair_cells

