import Rigidity_PatternSlack
import Rigidity_ColourIndependent
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

theorem saturated_pair_exterior (μ : Measure X) [IsFiniteMeasure μ] {U T N : Set X}
    (tm : MeasurableSet T) (nm : MeasurableSet N) (sub : T⊆U) {c : ℝ} (bound : μ.real (U \ N)≤c)
    (sat : μ.real T-μ.real (N∩T)=c) : μ ((U \ T) \ N)=0 := by
  have split:=measureReal_inter_add_diff (μ:=μ) (s:=T) nm
  rw [Set.inter_comm T N] at split
  have inc : T \ N ⊆ U \ N := fun _ h=>⟨sub h.1,h.2⟩
  have part := measureReal_diff (μ:=μ) inc (tm.diff nm)
  have eq : (U \ N) \ (T \ N)=(U \ T) \ N := by ext x;simp only [mem_diff];tauto
  rw [eq] at part
  have zero : μ.real ((U \ T) \ N)=0 := le_antisymm (by linarith) measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp zero |>.resolve_right (measure_ne_top μ _)

/-- The missing mass of a positive complementary pair is at most the hub
mass. At equality the typical hub row contains the entire permitted exterior
outside this pair, up to a null set. -/
theorem hub_pair_exhaustion (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (mass : ∀ j,μ.real (B j)=1/3) (alpha : kernelAlpha μ W=1/3)
    {m : ℕ} (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    {P Q R : Finset J} (p : P.card=m) (q : Q.card=m) (r : R.card=m)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R)
    {a b : J} (ab : a≠b) (ha : a∈P) (hb : b∈P) (positive : 0<μ.real (patternFibre B P)) :
    let T:=patternFibre B Q∪patternFibre B R
    let U:={y | Disjoint (membershipPattern B y) P}
    let gap:=μ.real T-localAlpha μ W T
    0≤gap ∧ gap≤μ.real (patternFibre B P) ∧
      (gap=μ.real (patternFibre B P) → ∀ᵐ x ∂μ,x∈patternFibre B P → μ ((U \ T) \ neighbours W x)=0) := by
  intro T U gap
  have tm : MeasurableSet T := (measurable_patternFibre (fun j=>(stable j).1) Q).union
    (measurable_patternFibre (fun j=>(stable j).1) R)
  have sub : T⊆U := by
    rintro y (h|h)
    · change Disjoint (membershipPattern B y) P;rw [show membershipPattern B y=Q from h];exact pq.symm
    · change Disjoint (membershipPattern B y) P;rw [show membershipPattern B y=R from h];exact pr.symm
  have all := (row_unused_budget μ wm wb triangle regular B stable mass alpha cover p ab ha hb).and
    (row_pair_alpha μ wm wb sy triangle regular B stable size cover p q r pq pr qr)
  have gaprow : ∀ᵐ x ∂μ,x∈patternFibre B P → μ.real (T \ neighbours W x)=gap ∧
          μ.real (U \ neighbours W x)≤μ.real (patternFibre B P) := by
    filter_upwards [all] with x row;intro hx
    refine ⟨?_,(row.1 hx).2⟩
    have split:=measureReal_inter_add_diff (μ:=μ) (s:=T) (measurable_prodMk_left (measurable_edges wm) : MeasurableSet (neighbours W x))
    have eq : μ.real (neighbours W x∩T)=localAlpha μ W T := row.2 hx
    rw [Set.inter_comm T _] at split
    change μ.real (neighbours W x∩T)+μ.real (T \ neighbours W x)=μ.real T at split
    dsimp [gap];linarith only [split,eq]
  obtain ⟨x,hx,facts⟩:=typical_in_part μ positive gaprow
  obtain ⟨bill,cap⟩:=facts hx
  have inc : T \ neighbours W x ⊆ U \ neighbours W x := fun _ h=>⟨sub h.1,h.2⟩
  refine ⟨bill ▸ measureReal_nonneg,bill ▸ (measureReal_mono inc).trans cap,?_⟩
  intro saturate
  filter_upwards [all] with y row;intro hy
  exact saturated_pair_exterior μ tm (measurable_prodMk_left (measurable_edges wm)) sub (row.1 hy).2
    (by have eq : μ.real (neighbours W y∩T)=localAlpha μ W T := row.2 hy
        rw [eq];exact saturate)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.saturated_pair_exterior
#print axioms SparseHalfSuite.Graphon.hub_pair_exhaustion
