import ThirdTraces
import ThirdSaturation
import ThirdHom

open MeasureTheory Set Filter R3Spectral Finset
namespace SparseHalfSuite.Graphon.Third
open ChvatalModel ChvatalModel.Supports
noncomputable section
variable {X : Type} [MeasurableSpace X]

def readLabel (t : Finset (Fin 12)) : Fin 20 := by
  classical
  exact if h : ∃ k,pattern k = t then Classical.choose h else 0

theorem labelled_fibre {t : Finset (Fin 12)} (h : ∃ k,pattern k=t) :
    pattern (readLabel t) = t := by
  unfold readLabel
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem label_canonical (i : Fin 12) : readLabel (near i) = baseLabel i := by
  apply pattern_labels.1
  rw [pattern_labels.2]
  exact labelled_fibre ⟨_,pattern_labels.2 i⟩

/-- Twelve measurable independent neighbourhoods with the Chvátal
incidence pattern. The finite rational proof is applied to the
disjointness graph only after deriving its hypotheses from this cover. -/
theorem chvatal_graphon (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X × X → ℝ} (mw : Measurable W) (bw : ∀ p, W p ∈ Set.Icc 0 1)
    (low : ∀ᵐ x ∂μ, 1/3 ≤ degree μ W x)
    (S : Fin 12 → Set X) (stable : ∀ i, stableSet μ W (S i))
    (size : ∀ i,1/3 ≤ μ.real (S i))
    (apart : ∀ i j,j∈near i → ∀ᵐ x ∂μ,x∈S i → x∉S j)
    (roots : ∀ i,0 < μ.real (block (trace S) (near i))) :
    kernelBeta μ W ≤ 23/1152 := by
  classical
  have legal : ∀ᵐ x ∂μ,∀ i∈trace S x,Disjoint (trace S x) (near i) := by
    have one : ∀ᵐ x ∂μ,∀ i j,j∈near i → x∈S i → x∉S j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      by_cases ji : j∈near i
      · exact (apart i j ji).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (ji h)
    filter_upwards [one] with x hx
    intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj nj
    exact hx i j nj ((trace_iff ..).mp hi) ((trace_iff ..).mp hj)
  have cap := legal.mono fun _ hx => independent_card _ hx
  have four := (trace_saturation μ (by decide : Fintype.card (Fin 12)=3*4)
      S (fun i => (stable i).1) size cap).1
  let c : X → Fin 20 := readLabel ∘ trace S
  have shape : ∀ᵐ x ∂μ, pattern (c x) = trace S x := by
    filter_upwards [legal,four] with x hx n
    have allowed : trace S x ∈ patternCandidates near :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,n⟩,hx⟩
    obtain ⟨k,_,eq⟩ := mem_image.mp (full_catalogue allowed)
    exact labelled_fibre ⟨k,eq⟩
  letI : MeasurableSpace (Finset (Fin 12)) := ⊤
  have mt : Measurable (trace S) :=
    measurable_to_countable' (trace_fibres S (fun i => (stable i).1))
  have mc : Measurable c := (measurable_of_finite readLabel).comp mt
  have bit i j : massMatrix graph i j ∈ Set.Icc 0 1 := by
    unfold massMatrix
    split <;> constructor <;> norm_num
  have top : ∀ᵐ p ∂(μ.prod μ), W p ≤ massMatrix graph (c p.1) (c p.2) := by
    filter_upwards [shared_trace μ S stable,Measure.quasiMeasurePreserving_fst.ae shape,
      Measure.quasiMeasurePreserving_snd.ae shape] with p dis one two
    by_cases edge : W p = 0
    · exact edge ▸ (bit _ _).1
    have free : Disjoint (pattern (c p.1)) (pattern (c p.2)) := by
      rw [one,two]
      exact dis edge
    simpa [massMatrix,graph,free] using (bw p).2
  obtain ⟨prob,cost,deg⟩ := finite_domination μ mw bw low c
    (fun i => mc (measurableSet_singleton i)) (massMatrix graph) bit top
  refine cost.trans (cost_all_supports _ prob ?_ deg)
  intro k hk
  have h : k∈active 0 := mem_union_left _ hk
  obtain ⟨j,rfl⟩ := (base_labelled.2.1 k).mp h
  apply (roots j).trans_le
  refine measureReal_mono ?_
  intro x hx
  change trace S x = near j at hx
  change readLabel (trace S x) = baseLabel j
  rw [hx,label_canonical]
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.labelled_fibre
#print axioms SparseHalfSuite.Graphon.Third.label_canonical
#print axioms SparseHalfSuite.Graphon.Third.chvatal_graphon
