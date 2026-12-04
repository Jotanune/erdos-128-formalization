import Rigidity_KernelDominance
import Rigidity_KernelTraceWeight

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def fibreWeight (ν : Measure X) {T : Type} (r : X → T) (t : T) := ν.real {x | r x = t}

theorem partition_weights (μ : Measure X) [IsFiniteMeasure μ] {T J : Type}
    (A : Set X) (r : X → T) (hr : ∀ t, MeasurableSet {x | r x=t}) (P : Set T) (e : J ⊕ J ≃ P) :
    let c := partitionLabel A r P e
    partMass μ c = sideValues (μ.real A) (partMass μ c restLabel)
      (fun j => fibreWeight (μ.restrict Aᶜ) r (e (.inl j)).val)
      (fun j => fibreWeight (μ.restrict Aᶜ) r (e (.inr j)).val) := by
  ext i
  have side (j : J ⊕ J) : partMass μ (partitionLabel A r P e) (outsideLabel j) =
      fibreWeight (μ.restrict Aᶜ) r (e j).val := by
    unfold partMass block fibreWeight
    rw [partition_sides,measureReal_restrict_apply (hr _),inter_comm]
  rcases i with (b|i)|i
  · cases b
    · change μ.real {x | partitionLabel A r P e x=coreLabel} = μ.real A
      rw [(partition_core A r P e).1]
    · rfl
  · exact side (.inl i)
  · exact side (.inr i)

/-- The oriented smaller and larger shores are constructed from the graphon row distribution.
The field floor on the exterior is the input from the neighborhood purchase argument. -/
theorem paired_model (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    (A : Set X) (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (maximum : ∀ S, stableSet μ W S → μ.real S ≤ μ.real A)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W)) :
    let ν := μ.restrict Aᶜ
    let r := sectionTrace (μ.restrict A) (measurable_edges hm)
    let F := flipTrace (μ.restrict A)
    let P := pairedRows ν r F
    ∃ (S : Set P) (e : S ⊕ S ≃ P), Countable S ∧
      (∀ j : S, (e (.inr j)).val = F (e (.inl j)).val) ∧
      (∀ j : S, 0 < fibreWeight ν r (e (.inl j)).val ∧
        fibreWeight ν r (e (.inl j)).val ≤ fibreWeight ν r (e (.inr j)).val ∧
        fibreWeight ν r (e (.inr j)).val ≤ 1/5) ∧
      (W ≤ᵐ[μ.prod μ] fun p => @matchingBill S (Classical.decEq S)
        (partitionLabel A r P e p.1) (partitionLabel A r P e p.2)) := by
  classical
  let ν := μ.restrict Aᶜ
  let r := sectionTrace (μ.restrict A) (measurable_edges hm)
  let F := flipTrace (μ.restrict A)
  let P := pairedRows ν r F
  have hr := measurable_fibre (μ.restrict A) (measurable_edges hm)
  have region := measurable_paired_region ν hr F
  letI : Countable P := region.1.to_subtype
  let ff := fun t : P => (⟨F t.val,flip_closed (flip_involution _) t.property⟩ : P)
  have iv : Function.Involutive ff := fun t => Subtype.ext (flip_involution _ t.val)
  have mA : (μ.restrict A) univ ≠ 0 := by
    apply (measureReal_ne_zero_iff (measure_ne_top _ _)).mp
    rw [measureReal_restrict_apply_univ,mass];norm_num
  have fix (t : P) : ff t ≠ t := fun eq => flip_no_fixed _ mA t.val (congrArg Subtype.val eq)
  obtain ⟨S,e,sz⟩ := orient_pairs ff iv fix (fun t => fibreWeight ν r t.val)
  letI : DecidableEq S := Classical.decEq S
  have pair (j : S) : (e (.inr j)).val = F (e (.inl j)).val := by rw [(sz j).1,(sz j).2.1]
  refine ⟨S,e,inferInstance,pair,?_,?_⟩
  · intro j
    have big := (e (.inl j)).property.1
    have pos : 0 < fibreWeight ν r (e (.inl j)).val :=
      ENNReal.toReal_pos (ne_of_gt big) (measure_ne_top _ _)
    have size := paired_trace_mass μ hm A mass low (e (.inr j)).property
    have cap := fibre_cap_from_trace μ hm hw sy ht ind maximum (e (.inr j)).val (by rw [size];norm_num)
    refine ⟨pos,?_,cap.trans_eq size⟩
    change fibreWeight ν r (e (.inl j)).val ≤ fibreWeight ν r (e (.inr j)).val
    rw [(sz j).1,(sz j).2.1]
    exact (sz j).2.2
  · apply partition_dominates μ hm hw A ind.1 r hr P region.2 e F (flip_involution _) pair
    have isolated := (paired_kernel μ hm hw ht A mass low).2.2
    filter_upwards [exterior_edges μ hm hw ht A mass low,isolated] with x edges no
    by_cases inP : r x ∈ P
    · exact edges.mono fun _ h edge => ⟨inP,(h edge).1⟩
    · exact (no inP).mono fun _ h edge => False.elim (h edge)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.partition_weights
#print axioms SparseHalfSuite.Graphon.paired_model

