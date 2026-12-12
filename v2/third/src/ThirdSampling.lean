import ThirdTraces
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon.Third
noncomputable section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {n : ℕ}

def iid (μ : Measure X) (k : ℕ) := Measure.pi (fun _ : Fin k => μ)

instance (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) : IsProbabilityMeasure (iid μ k) := by
  unfold iid
  infer_instance

theorem single_ae (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin n) {P : X → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ t ∂iid μ n, P (t i) :=
  (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ) (i:=i)).eventually h

theorem pair_ae (μ : Measure X) [IsProbabilityMeasure μ]
    {i j : Fin (n+1)} (ne : j ≠ i) {P : X × X → Prop} (h : ∀ᵐ p ∂(μ.prod μ),P p) :
    ∀ᵐ t ∂iid μ (n+1), P (t i,t j) := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  obtain ⟨B,sub,mb,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have skip : ∀ᵐ p ∂(μ.prod μ),p∉B := by simpa [ae_iff] using zero
  have off : ∀ᵐ q ∂(μ.prod (iid μ n)),(q.1,q.2 k) ∉ B := by
    have mf : Measurable (fun q : X × (Fin n → X) => (q.1,q.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have ms : MeasurableSet {q : X × (Fin n → X) | (q.1,q.2 k) ∉ B} := mf mb.compl
    apply (Measure.ae_prod_iff_ae_ae ms).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod skip] with x hx
    exact single_ae μ k (P:=fun y => (x,y)∉B) hx
  have split := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  filter_upwards [split.quasiMeasurePreserving.ae off] with t ht
  exact by_contra (fun bad => ht (sub bad))

/-- Almost every member of a measurable set lies on a section of
positive measure, with the second coordinate held fixed. -/
theorem section_positive (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] {A : Set (X × Y)} (ma : MeasurableSet A) :
    ∀ᵐ p ∂(μ.prod ν), p∈A → 0 < μ ((fun x => (x,p.2)) ⁻¹' A) := by
  let f (y : Y) := μ ((fun x => (x,y)) ⁻¹' A)
  have mf : Measurable f := measurable_measure_prodMk_right ma
  have law : ∀ᵐ q ∂(ν.prod μ), q.swap ∈ A → 0 < f q.1 := by
    have good : MeasurableSet {q : Y × X | q.swap ∈ A → 0 < f q.1} := by
      have g : {q : Y × X | q.swap ∈ A → 0 < f q.1} =
          (Prod.swap ⁻¹' A)ᶜ ∪ {q | 0 < f q.1} := by
        ext q
        simp [imp_iff_not_or]
      rw [g]
      exact (measurable_swap ma).compl.union
        (measurableSet_lt measurable_const (mf.comp measurable_fst))
    apply (Measure.ae_prod_iff_ae_ae good).mpr
    apply Eventually.of_forall
    intro y
    by_cases h : 0 < f y
    · exact Eventually.of_forall fun _ _ => h
    · have zero : μ ((fun x => (x,y)) ⁻¹' A) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
      have skip : ∀ᵐ x ∂μ, x ∉ (fun x => (x,y)) ⁻¹' A := by simpa [ae_iff] using zero
      exact skip.mono fun _ hx edge => False.elim (hx edge)
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae law

theorem coordinate_positive (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin (n+1)) {A : Set (Fin (n+1) → X)} (ma : MeasurableSet A) :
    ∀ᵐ t ∂iid μ (n+1), t∈A → 0 < μ {x | Function.update t i x ∈ A} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
  have split := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have good := section_positive μ (iid μ n) (e.symm.measurable ma)
  filter_upwards [split.quasiMeasurePreserving.ae good] with t ht
  intro inside
  have hit : e t ∈ e.symm ⁻¹' A := by simpa using inside
  have move (x : X) : e.symm (x,(e t).2) = Function.update t i x := by
    funext j
    change i.insertNth (α:=fun _ => X) x (fun k => t (i.succAbove k)) j = _
    by_cases h : j=i
    · subst j
      simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      rw [Fin.insertNth_apply_succAbove,Function.update_of_ne (i.succAbove_ne k)]
  have eq : {x | Function.update t i x ∈ A} =
      (fun x => (x,(e t).2)) ⁻¹' (e.symm ⁻¹' A) := by
    ext x
    simp only [Set.mem_setOf,mem_preimage,move]
  rw [eq]
  exact ht hit
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.single_ae
#print axioms SparseHalfSuite.Graphon.Third.pair_ae
#print axioms SparseHalfSuite.Graphon.Third.section_positive
#print axioms SparseHalfSuite.Graphon.Third.coordinate_positive
