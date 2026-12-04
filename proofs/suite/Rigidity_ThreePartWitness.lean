import Rigidity_SecondWitnessIndex
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence
noncomputable section

def endpoint (e s : Bool) : Site:=.inr (.inl (e,s))
def centre (z : Bool) : Site:=.inr (.inr z)

/-- The finite chart can be filled from six rooted traces, two actual
anticomplete edges and a pair of complementary centre choices. -/
theorem fill_chart {I : Type} {E : I→I→Prop} (sy : Symmetric E) (ir : Irreflexive E)
    (v : Site→I) (b₀ b₁ : Bool)
    (roots : ∀ r j,rootIndex r∈pattern (siteLabel j) ↔ E (v (.inl r)) (v j))
    (partner : ∀ e,E (v (endpoint e false)) (v (endpoint e true)))
    (apart : ∀ e f s t,e≠f → ¬E (v (endpoint e s)) (v (endpoint f t)))
    (separate : ∀ j k,¬E (v (centre j)) (v (centre k)))
    (choices : ∀ e s z,E (v (centre z)) (v (endpoint e s)) ↔ s=phase b₀ b₁ e z) :
    ∃ tour : Fin 12→I,∀ i j,j∈ChvatalModel.near i ↔ E (tour i) (tour j) := by
  have root (r : Fin 6) (j : Site) : decide (rootIndex r∈pattern (siteLabel j))=true ↔ E (v (.inl r)) (v j) := by
    rw [decide_eq_true_eq];exact roots r j
  have active (e s f t : Bool) : ((e==f)&&(s != t))=true ↔ E (v (endpoint e s)) (v (endpoint f t)) := by
    by_cases same : e=f
    · subst f;cases s <;> cases t <;> simp only [beq_self_eq_true,Bool.true_and] <;> first
      | exact ⟨fun _=>partner _,fun _=>rfl⟩
      | exact ⟨fun _=>sy (partner _),fun _=>rfl⟩
      | exact ⟨fun h=>by contradiction,fun h=>False.elim (ir _ h)⟩
    · simp [same,apart e f s t same]
  have read (i j : Site) : incidence b₀ b₁ i j=true ↔ E (v i) (v j) := by
    rcases i with r|⟨e,s⟩|u <;> rcases j with g|⟨f,t⟩|k
    · exact root _ _
    · exact root _ _
    · exact root _ _
    · exact (root _ _).trans ⟨fun h=>sy h,fun h=>sy h⟩
    · exact active e s f t
    · change (s==phase b₀ b₁ e k)=true ↔ _
      rw [beq_iff_eq];exact (choices e s k).symm.trans ⟨fun h=>sy h,fun h=>sy h⟩
    · exact (root _ _).trans ⟨fun h=>sy h,fun h=>sy h⟩
    · change (t==phase b₀ b₁ f u)=true ↔ _
      rw [beq_iff_eq];exact (choices f t u).symm
    · exact ⟨fun bad=>by contradiction,fun e=>False.elim (separate _ _ e)⟩
  exact ⟨v∘chart b₀ b₁,fun i j=>((exact_charts b₀ b₁) i j).trans (read _ _)⟩
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.fill_chart

