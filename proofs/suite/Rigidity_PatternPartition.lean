import Rigidity_ThirdMultiplicity
import Rigidity_ThirdMaximalRows
open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [DecidableEq J]

def membershipPattern (B : J→Set X) (x : X) : Finset J := by
  classical exact Finset.univ.filter (fun j=>x∈B j)

omit [MeasurableSpace X] [DecidableEq J] in
theorem mem_membershipPattern (B : J→Set X) (x : X) (j : J) : j∈membershipPattern B x ↔ x∈B j := by
  classical simp [membershipPattern]

def patternFibre (B : J→Set X) (P : Finset J) := {x | membershipPattern B x=P}

theorem measurable_patternFibre {B : J→Set X} (bm : ∀ j,MeasurableSet (B j)) (P : Finset J) :
    MeasurableSet (patternFibre B P) := by
  classical
  have eq : patternFibre B P=⋂ j,if j∈P then B j else (B j)ᶜ := by
    ext x;rw [mem_iInter];constructor
    · intro inside j
      have same : membershipPattern B x=P := inside
      by_cases hj : j∈P
      · rw [if_pos hj];exact (mem_membershipPattern B x j).mp (same.symm ▸ hj)
      · rw [if_neg hj];exact fun member=>hj (same ▸ (mem_membershipPattern B x j).mpr member)
    · intro all
      apply Finset.ext;intro j;rw [mem_membershipPattern]
      by_cases hj : j∈P
      · exact iff_of_true (by simpa [hj] using all j) hj
      · exact iff_of_false (by simpa [hj] using all j) hj
  rw [eq];apply MeasurableSet.iInter;intro j;split <;> first | exact bm j | exact (bm j).compl

omit [MeasurableSpace X] [DecidableEq J] in
theorem pattern_size (B : J→Set X) (x : X) : ((membershipPattern B x).card:ℝ)=multiplicity B x := by
  classical
  unfold membershipPattern multiplicity
  rw [Finset.card_filter];push_cast
  apply Finset.sum_congr rfl;intro j _
  by_cases hj : x∈B j <;> simp [hj]

theorem finite_pattern_cover (μ : Measure X) {W : X×X→ℝ} (B : J→Set X)
    (stable : ∀ j,stableSet μ W (B j)) (m : ℕ) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) :
    (∀ P,MeasurableSet (patternFibre B P)) ∧ (∀ᵐ x ∂μ,(membershipPattern B x).card=m) ∧
      ∀ᵐ p ∂(μ.prod μ),0<W p → Disjoint (membershipPattern B p.1) (membershipPattern B p.2) := by
  have card : ∀ᵐ x ∂μ,(membershipPattern B x).card=m := by
    filter_upwards [cover] with x hx
    exact_mod_cast (pattern_size B x).trans hx
  refine ⟨measurable_patternFibre (fun j=>(stable j).1),card,?_⟩
  filter_upwards [ae_all_iff.mpr (fun j=>(stable j).2)] with p off
  intro edge;apply Finset.disjoint_left.mpr
  intro j u v
  exact edge.ne' (off j ((mem_membershipPattern B p.1 j).mp u) ((mem_membershipPattern B p.2 j).mp v))

theorem opposite_pattern {m : ℕ} (size : Fintype.card J=3*m) {P Q R : Finset J}
    (p : P.card=m) (q : Q.card=m) (r : R.card=m)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R) : R=(P∪Q)ᶜ := by
  have sub : R⊆(P∪Q)ᶜ := by
    intro k hk;rw [Finset.mem_compl,Finset.mem_union];rintro (h|h)
    · exact Finset.disjoint_left.mp pr h hk
    · exact Finset.disjoint_left.mp qr h hk
  apply Finset.eq_of_subset_of_card_le sub
  rw [Finset.card_compl,Finset.card_union_of_disjoint pq,p,q,r,size];omega
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.mem_membershipPattern
#print axioms SparseHalfSuite.Graphon.measurable_patternFibre
#print axioms SparseHalfSuite.Graphon.pattern_size
#print axioms SparseHalfSuite.Graphon.finite_pattern_cover
#print axioms SparseHalfSuite.Graphon.opposite_pattern
