import Rigidity_PatternCompact
import Rigidity_ColourHeavyAtom
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem single_cover_colours (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (B : Fin 3→Set X) (stable : ∀ j,stableSet μ W (B j))
    (one : ∀ᵐ x ∂μ,multiplicity (fun j=>(B j)) x=1) :
    ∃ c : X→Fin 3,∀ j,stableSet μ W (block c j) := by
  classical
  let c (x : X) : Fin 3 := if x∈(B 0) then 0 else if x∈(B 1) then 1 else 2
  have lives : ∀ᵐ x ∂μ,x∈(B (c x)) := by
    filter_upwards [one] with x h
    by_cases h0 : x∈(B 0)
    · simp [c,h0]
    by_cases h1 : x∈(B 1)
    · simp [c,h0,h1]
    have h2 : x∈(B 2) := by
      by_contra absent
      unfold multiplicity at h;rw [Fin.sum_univ_three] at h
      simp [Set.indicator,h0,h1,absent] at h
    simpa [c,h0,h1] using h2
  have rel (i : Fin 3) : MeasurableSet (block c i) := by
    have e0 : block c 0=(B 0) := by ext x;by_cases a : x∈(B 0) <;> by_cases b : x∈(B 1) <;> simp [block,c,a,b]
    have e1 : block c 1=(B 0)ᶜ∩(B 1) := by ext x;by_cases a : x∈(B 0) <;> by_cases b : x∈(B 1) <;> simp [block,c,a,b]
    have e2 : block c 2=(B 0)ᶜ∩(B 1)ᶜ := by ext x;by_cases a : x∈(B 0) <;> by_cases b : x∈(B 1) <;> simp [block,c,a,b]
    fin_cases i
    · change MeasurableSet (block c 0);rw [e0];exact (stable 0).1
    · change MeasurableSet (block c 1);rw [e1];exact (stable 0).1.compl.inter (stable 1).1
    · change MeasurableSet (block c 2);rw [e2];exact (stable 0).1.compl.inter (stable 1).1.compl
  refine ⟨c,fun i=>⟨rel i,?_⟩⟩
  filter_upwards [(stable i).2,Measure.quasiMeasurePreserving_fst.ae lives,Measure.quasiMeasurePreserving_snd.ae lives] with p st a b
  intro hi hj
  change c p.1=i at hi;change c p.2=i at hj
  exact st (hi ▸ a) (hj ▸ b)

/-- A uniform strict window for the three marked independent classes, at
every prescribed bound strictly above the exactly regular cost. -/
theorem three_mark_window (compactness : KernelCutCompactness) (counting : StarBookCounting)
    {b : ℝ} (strict : 1/54<b) :
    ∃ η : ℝ,0<η ∧ ∀ U : ℝ×ℝ→ℝ, AdmissibleKernel U →
      (∀ᵐ x ∂levelMeasure,1/3-η≤degree levelMeasure U x) → kernelAlpha levelMeasure U≤1/3+η →
      ∀ D : Fin 3→Set ℝ, (∀ j,stableSet levelMeasure U (D j)) → (∀ j,1/3-η≤levelMeasure.real (D j)) →
      (∀ᵐ x ∂levelMeasure,multiplicity D x≤1) → kernelBeta levelMeasure U<b := by
  by_contra! h
  let middle:=(1/54+b)/2
  have lo : 1/54<middle := by dsimp [middle];linarith
  have hi : middle<b := by dsimp [middle];linarith
  have seq (η : ℝ) (pos : 0<η) := h η pos
  obtain ⟨W,hw,rg,al,cost,B,sets,cover⟩:=marked_third_limit (J:=Fin 3) compactness counting
    (m:=1) (by decide) (b:=middle) (by
      intro η pos
      obtain ⟨U,hu,low,high,D,ind,mass,cap,fails⟩:=seq η pos
      exact ⟨U,hu,low,high,hi.trans_le fails,D,ind,mass,by simpa using cap⟩)
  obtain ⟨c,clean⟩:=single_cover_colours levelMeasure (fun j=>(B j).val) (fun j=>(sets j).1) (by simpa using cover)
  have pay:=regular_three_colour_half levelMeasure hw.meas hw.range hw.sym hw.triangle c clean al rg
  exact lo.not_ge (cost.trans pay)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.single_cover_colours
#print axioms SparseHalfSuite.Graphon.three_mark_window
