import Inertia_PairedShore
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.Minimum
open PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def matrixOf (E : I→I→Prop) [DecidableRel E] : M I := fun i j=>if E i j then 1 else 0
def Three (E : I→I→Prop) (a b : I) := ∃ x y,E a x ∧ E x y ∧ E y b

/-- Order minimality among weighted triangle-free violations; the auxiliary graph may have
arbitrary normalized weights, including zero on unused sites. -/
def MinimalOrder (n : ℕ) : Prop := ∀ (J : Type) [Fintype J] (E : J→J→Prop) [DecidableRel E],
  Fintype.card J<n → Symmetric E → Irreflexive E → TriangleFree E →
  ∀ p : V J,capacities p → beta (matrixOf E) p≤1/50

def merged (E : I→I→Prop) (a b : I) (i j : {i : I // i≠b}) : Prop :=
  E i.val j.val ∨ (i.val=a ∧ E b j.val) ∨ (j.val=a ∧ E i.val b)

omit [Fintype I] in
theorem merged_safe {E : I→I→Prop} (sym : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) {a b : I} (non : ¬ E a b) (no : ¬Three E a b) :
    Symmetric (merged E a b) ∧ Irreflexive (merged E a b) ∧ TriangleFree (merged E a b) := by
  classical
  have symmetry : Symmetric (merged E a b) := by
    intro i j h
    rcases h with h|⟨h,e⟩|⟨h,e⟩
    · exact Or.inl (sym h)
    · exact Or.inr (Or.inr ⟨h,sym e⟩)
    · exact Or.inr (Or.inl ⟨h,sym e⟩)
  have loop : Irreflexive (merged E a b) := by
    intro i h
    rcases h with h|⟨h,e⟩|⟨h,e⟩
    · exact ir _ h
    · exact non (h ▸ sym e)
    · exact non (h ▸ e)
  have anchored {i j k : {i : I // i≠b}} (hi : i.val=a) (ij : merged E a b i j)
      (jk : merged E a b j k) (ki : merged E a b k i) : False := by
    have nj : j.val≠a := fun eq=>loop _ ((Subtype.ext (eq.trans hi.symm) : j=i) ▸ ij)
    have nk : k.val≠a := fun eq=>loop _ ((Subtype.ext (eq.trans hi.symm) : k=i) ▸ ki)
    have mid : E j.val k.val := by simpa [merged,nj,nk] using jk
    have left : E a j.val ∨ E b j.val := by simpa [merged,hi,nj] using ij
    have right : E k.val a ∨ E k.val b := by simpa [merged,hi,nk] using ki
    rcases left with l|l <;> rcases right with r|r
    · exact tf _ _ _ l mid r
    · exact no ⟨_,_,l,mid,r⟩
    · exact no ⟨_,_,sym r,sym mid,sym l⟩
    · exact tf _ _ _ l mid r
  refine ⟨symmetry,loop,?_⟩
  intro i j k ij jk ki
  by_cases a₁ : i.val=a
  · exact anchored a₁ ij jk ki
  by_cases a₂ : j.val=a
  · exact anchored a₂ jk ki ij
  by_cases a₃ : k.val=a
  · exact anchored a₃ ki ij jk
  exact tf i.val j.val k.val (by simpa [merged,a₁,a₂] using ij)
    (by simpa [merged,a₂,a₃] using jk) (by simpa [merged,a₃,a₁] using ki)

theorem three_edge_path {E : I→I→Prop} [DecidableRel E] (sym : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w)
    (bad : 1/50<beta (matrixOf E) w) (minimal : MinimalOrder (Fintype.card I))
    {a b : I} (different : a≠b) (non : ¬E a b) : Three E a b := by
  classical
  by_contra absent
  let J := {i : I // i≠b}
  let phi (i : I) : J := if h : i=b then ⟨a,different⟩ else ⟨i,h⟩
  let F : J→J→Prop := merged E a b
  letI : DecidableRel F := Classical.decRel _
  obtain ⟨sy,lo,tr⟩ := merged_safe sym ir tf non absent
  have size : Fintype.card J<Fintype.card I := by
    apply Fintype.card_lt_of_injective_not_surjective (fun i : J=>i.val) Subtype.val_injective
    intro onto
    obtain ⟨x,xe⟩ := onto b
    exact x.property xe
  have mapE i j (e : E i j) : F (phi i) (phi j) := by
    by_cases h : i=b
    · subst i
      have jn : j≠b := fun eq=>ir _ (eq ▸ e)
      exact Or.inr (Or.inl ⟨by simp [phi],by simpa [phi,jn] using e⟩)
    · by_cases jn : j=b
      · subst j
        exact Or.inr (Or.inr ⟨by simp [phi],by simpa [phi,h] using e⟩)
      · exact Or.inl (by simpa [phi,h,jn] using e)
  have monotone i j : matrixOf E i j≤matrixOf F (phi i) (phi j) := by
    by_cases edge : E i j
    · simp [matrixOf,edge,mapE i j edge]
    · simp [matrixOf,edge];split <;> norm_num
  have host := minimal J F size sy lo tr _ (push_capacity phi hw)
  exact (not_le_of_gt bad) ((hom_bound phi monotone hw).trans host)

end
end SparseHalfSuite.Minimum
#print axioms SparseHalfSuite.Minimum.merged_safe
#print axioms SparseHalfSuite.Minimum.three_edge_path
