import Rigidity_KernelFiveCells

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem single_exterior (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ha : MeasurableSet A) (mass : μ.real A = 2/5)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    (s : MeasSet X)
    (single : ∀ t ∈ pairedRows (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm)) (flipTrace _),
      t = traceOf _ s ∨ t = flipTrace _ (traceOf _ s)) :
    let P := outsideFibre μ hm A s
    let Q := outsideFibre μ hm A (traceComplement ha s)
    ∀ᵐ z ∂(μ.prod μ), z.1 ∉ A → z.2 ∉ A → 0 < W z →
      ((z.1 ∈ P ∧ z.2 ∈ Q) ∨ (z.1 ∈ Q ∧ z.2 ∈ P)) := by
  let ν := μ.restrict A
  let r := sectionTrace ν (measurable_edges hm)
  let a := traceOf ν s
  let F := flipTrace ν
  let pair := pairedRows (μ.restrict Aᶜ) r F
  let P := outsideFibre μ hm A s
  let Q := outsideFibre μ hm A (traceComplement ha s)
  have f : traceOf ν (traceComplement ha s) = F a := relative_flip μ ha s
  have pm : MeasurableSet P := ha.compl.inter (measurable_fibre _ _ _)
  have qm : MeasurableSet Q := ha.compl.inter (measurable_fibre _ _ _)
  let bad := (Aᶜ ×ˢ Aᶜ) ∩ edges W
  let both := (P ×ˢ Q) ∪ (Q ×ˢ P)
  have mb : MeasurableSet (badᶜ ∪ both) :=
    ((ha.compl.prod ha.compl).inter (measurable_edges hm)).compl.union ((pm.prod qm).union (qm.prod pm))
  have iso := (paired_kernel μ hm hw ht A mass low).2.2
  have ok : ∀ᵐ z ∂(μ.prod μ), z ∈ badᶜ ∪ both := by
    apply (Measure.ae_prod_iff_ae_ae mb).mpr
    filter_upwards [(ae_restrict_iff' ha.compl).mp (exterior_edges μ hm hw ht A mass low),
      (ae_restrict_iff' ha.compl).mp iso] with x ex ix
    by_cases xa : x ∈ A
    · exact Eventually.of_forall fun y => Or.inl fun h => h.1.1 xa
    by_cases xp : r x ∈ pair
    · filter_upwards [(ae_restrict_iff' ha.compl).mp (ex xa)] with y ey
      by_cases good : (x,y) ∈ bad
      · right
        have matchY : r y = F (r x) := (ey good.1.2 good.2).1
        rcases single _ xp with left|right
        · exact Or.inl ⟨⟨xa,left⟩,good.1.2,matchY.trans ((congrArg F left).trans f.symm)⟩
        · exact Or.inr ⟨⟨xa,right.trans f.symm⟩,good.1.2,matchY.trans ((congrArg F right).trans (flip_involution ν a))⟩
      · exact Or.inl good
    · filter_upwards [(ae_restrict_iff' ha.compl).mp (ix xa xp)] with y ey
      exact Or.inl fun h => ey h.1.2 h.2
  exact ok.mono fun _ h x y e => h.resolve_left fun off => off ⟨⟨x,y⟩,e⟩

theorem single_pentagon (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    (a : Trace (μ.restrict A)) (am : traceMass _ a = 1/5)
    (single : ∀ t ∈ pairedRows (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm)) (flipTrace _),
      t = a ∨ t = flipTrace _ a)
    (weights : let w := fibreWeight (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm))
      w a = 1/5 ∧ w (flipTrace _ a) = 1/5) :
    ∃ c : X → Fin 5, Measurable c ∧ partMass μ c = Regular.uniform (Fin 5) ∧
      W =ᵐ[μ.prod μ] fun z => realMatrix Pentagon.adjacent (c z.1) (c z.2) := by
  obtain ⟨s,sa,rs,ms⟩ := inside_rep μ ind.1 a
  let t := traceComplement ind.1 s
  let P := outsideFibre μ hm A s
  let Q := outsideFibre μ hm A t
  have ft : traceOf (μ.restrict A) t = flipTrace _ a := (relative_flip μ ind.1 s).trans (congrArg _ rs)
  have nonzero : (μ.restrict A) univ ≠ 0 := by
    apply (measureReal_ne_zero_iff (measure_ne_top _ _)).mp
    rw [measureReal_restrict_apply_univ,mass];norm_num
  have ap : Disjoint A P := disjoint_left.mpr fun _ h p => p.1 h
  have aq : Disjoint A Q := disjoint_left.mpr fun _ h q => q.1 h
  have pq : Disjoint P Q := disjoint_left.mpr fun _ p q =>
    flip_no_fixed _ nonzero a (ft.symm.trans ((q.2.symm.trans p.2).trans rs))
  have pm : MeasurableSet P := ind.1.compl.inter (measurable_fibre _ _ _)
  have qm : MeasurableSet Q := ind.1.compl.inter (measurable_fibre _ _ _)
  have wp : μ.real P = 1/5 := by change μ.real (outsideFibre μ hm A s) = _;rw [outside_weight,rs];exact weights.1
  have wq : μ.real Q = 1/5 := by change μ.real (outsideFibre μ hm A t) = _;rw [outside_weight,ft];exact weights.2
  obtain ⟨mc,wc⟩ := balanced_pentMap μ ind.1 pm qm s.property ap aq pq sa mass wp wq (ms.trans am)
  have ex := single_exterior μ hm hw ht ind.1 mass low s (by simpa only [rs] using single)
  have q := (fibre_gate μ hm ind.1 t).mono fun _ row q a ed => (row q a ed).2
  exact ⟨_,mc,wc,restore_pentagon μ _ mc wc hm hw
    (pent_domination μ hw sy ind pq ex (fibre_gate μ hm ind.1 s) q) beta⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.single_exterior
#print axioms SparseHalfSuite.Graphon.single_pentagon

