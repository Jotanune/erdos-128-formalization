import Rigidity_PatternOpposite
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- Replacing the part of a maximum independent set in an isolated pair of
fibres cannot increase its mass. -/
theorem maximal_section (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wb : ∀ p,0≤W p) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    {N T : Set X} (row : stableSet μ W N) (full : μ.real N=kernelAlpha μ W)
    (tm : MeasurableSet T) (off : noEdges μ W (N \ T) T) {Z : Set X}
    (stable : stableSet μ W Z) (sub : Z⊆T) : μ.real Z≤μ.real (N∩T) := by
  have rest:=stable_subset μ row (row.1.diff tm) (Set.diff_subset)
  have no := off.mono (fun _ facts l r=>facts l (sub r))
  have self {A : Set X} (s : stableSet μ W A) : noEdges μ W A A := s.2.mono fun _ eq l r=>(eq l r).le.not_gt
  have best:=independent_le_alpha μ (independent_union μ wb rest.1 stable.1 (self rest) no
    (noEdges_swap μ sy no) (self stable))
  have dis : Disjoint (N \ T) Z := Set.disjoint_left.mpr fun _ l r=>l.2 (sub r)
  rw [measureReal_union dis stable.1,←full] at best
  have partition := measureReal_inter_add_diff (μ:=μ) (s:=N) tm
  linarith

theorem isolated_pattern_pair (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) {m : ℕ} (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) {P Q R : Finset J}
    (p : P.card=m) (q : Q.card=m) (r : R.card=m)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R) :
    let T:=patternFibre B Q∪patternFibre B R
    ∀ᵐ x ∂μ,x∈patternFibre B P → noEdges μ W (neighbours W x \ T) T := by
  intro T
  obtain ⟨_,card,off⟩:=finite_pattern_cover μ B stable m cover
  have rows:=Measure.ae_ae_of_ae_prod off
  filter_upwards [rows] with x row
  intro hub
  change membershipPattern B x=P at hub
  have xrow : ∀ᵐ u ∂μ,u∈neighbours W x → Disjoint P (membershipPattern B u) := by
    simpa only [←hub] using row
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (xrow.and card),off] with e hc empty
  intro outside inside edge
  have dj:=hc.1 outside.1
  have d2:=empty edge
  rcases inside with v|v
  · change membershipPattern B e.2=Q at v
    rw [v] at d2
    have eq:=(opposite_pattern size p q hc.2 pq dj d2.symm).trans (opposite_pattern size p q r pq pr qr).symm
    exact outside.2 (Or.inr eq)
  · change membershipPattern B e.2=R at v
    rw [v] at d2
    have eq:=(opposite_pattern size p r hc.2 pr dj d2.symm).trans (opposite_pattern size p r q pr pq qr.symm).symm
    exact outside.2 (Or.inl eq)

def localAlpha (μ : Measure X) (W : X×X→ℝ) (T : Set X) :=
  sSup {v : ℝ | ∃ Z : Set X,stableSet μ W Z ∧ Z⊆T ∧ μ.real Z=v}

theorem maximal_section_mass (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wb : ∀ p,0≤W p) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    {N T : Set X} (row : stableSet μ W N) (full : μ.real N=kernelAlpha μ W)
    (tm : MeasurableSet T) (off : noEdges μ W (N \ T) T) :
    μ.real (N∩T)=localAlpha μ W T := by
  let V := {v : ℝ | ∃ Z : Set X,stableSet μ W Z ∧ Z⊆T ∧ μ.real Z=v}
  have inside : μ.real (N∩T)∈V := ⟨_,stable_subset μ row (row.1.inter tm) Set.inter_subset_left,Set.inter_subset_right,rfl⟩
  have bound : ∀ z∈V,z≤μ.real (N∩T) := by
    rintro z ⟨Z,st,sub,hz⟩;rw [←hz];exact maximal_section μ wb sy row full tm off st sub
  exact le_antisymm (le_csSup ⟨_,fun z hz=>bound z hz⟩ inside) (csSup_le ⟨_,inside⟩ bound)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.maximal_section
#print axioms SparseHalfSuite.Graphon.isolated_pattern_pair
#print axioms SparseHalfSuite.Graphon.maximal_section_mass
