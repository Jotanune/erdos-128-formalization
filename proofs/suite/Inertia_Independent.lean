import Inertia_Minimum
open Finset
namespace SparseHalfSuite.Independent
noncomputable section
variable {I : Type} [DecidableEq I]

def stable (E : I→I→Prop) (s : Finset I) : Prop := ∀ i∈s,∀ j∈s,¬E i j

def maximal (E : I→I→Prop) (s t : Finset I) : Prop :=
  t⊆s ∧ stable E t ∧ ∀ i∈s,i∉t → ∃ j∈t,E i j

def family (E : I→I→Prop) (s : Finset I) : Finset (Finset I) := by
  classical
  exact s.powerset.filter (maximal E s)

omit [DecidableEq I] in
theorem member {E : I→I→Prop} {s t : Finset I} : t∈family E s ↔ maximal E s t := by
  classical
  simp only [family,mem_filter,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.1,h⟩⟩

def hood (E : I→I→Prop) (s : Finset I) (u : I) : Finset I := by
  classical
  exact s.filter fun i=>i=u ∨ E u i

theorem in_hood {E : I→I→Prop} {s : Finset I} {i u : I} :
    i∈hood E s u ↔ i∈s ∧ (i=u ∨ E u i) := by classical simp [hood]

theorem branch {E : I→I→Prop} (sym : Symmetric E) {s t : Finset I} (h : maximal E s t)
    {v : I} (hv : v∈s) :
    ∃ u∈hood E s v, u∈t ∧ maximal E (s\hood E s u) (t.erase u) := by
  classical
  have meet : ∃ u∈t,u=v ∨ E v u := by
    by_cases inT : v∈t
    · exact ⟨v,inT,Or.inl rfl⟩
    · obtain ⟨u,hu,vu⟩ := h.2.2 v hv inT
      exact ⟨u,hu,Or.inr vu⟩
  obtain ⟨u,hu,near⟩ := meet
  refine ⟨u,in_hood.mpr ⟨h.1 hu,near⟩,hu,?_,?_,?_⟩
  · intro j hj
    obtain ⟨ne,jt⟩ := mem_erase.mp hj
    exact mem_sdiff.mpr ⟨h.1 jt,fun bad=>(in_hood.mp bad).2.elim ne (h.2.1 u hu j jt)⟩
  · intro i hi j hj;exact h.2.1 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
  · intro i hi missing
    obtain ⟨ins,out⟩ := mem_sdiff.mp hi
    have ne : i≠u := fun eq=>out (in_hood.mpr ⟨ins,Or.inl eq⟩)
    obtain ⟨j,jt,ij⟩ := h.2.2 i ins (fun it=>missing (mem_erase.mpr ⟨ne,it⟩))
    refine ⟨j,mem_erase.mpr ⟨?_,jt⟩,ij⟩
    rintro rfl
    exact out (in_hood.mpr ⟨ins,Or.inr (sym ij)⟩)

def countBound : ℕ→ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 6

theorem small_recurrence {n d : ℕ} (size : n≤5) (d0 : 1≤d) (dn : d≤n) :
    d*countBound (n-d)≤countBound n := by
  interval_cases n <;> interval_cases d <;> decide

theorem up_to_five {E : I→I→Prop} (sym : Symmetric E) (s : Finset I) (size : s.card≤5) :
    (family E s).card ≤ countBound s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : s=∅
    · subst s
      have sub : family E ∅ ⊆ (∅ : Finset I).powerset := by
        intro t ht;exact mem_powerset.mpr (member.mp ht).1
      simpa [←hn,countBound] using card_le_card sub
    · obtain ⟨v,hv,least⟩ := exists_min_image s (fun j=>(hood E s j).card) (nonempty_iff_ne_empty.mpr empty)
      let d := (hood E s v).card
      have sub u : hood E s u ⊆ s := fun i hi=>(in_hood.mp hi).1
      have d0 : 0<d := card_pos.mpr ⟨v,in_hood.mpr ⟨hv,Or.inl rfl⟩⟩
      have dn : d≤n := hn ▸ card_le_card (sub v)
      let images := fun u=> (family E (s\hood E s u)).image (insert u)
      have union : family E s ⊆ (hood E s v).biUnion images := by
        intro t ht
        obtain ⟨u,uh,ut,rest⟩ := branch sym (member.mp ht) hv
        exact mem_biUnion.mpr ⟨u,uh,mem_image.mpr ⟨_,member.mpr rest,insert_erase ut⟩⟩
      have bound u (hu : u∈hood E s v) : (images u).card ≤ countBound (n-d) := by
        have minU := least u (sub v hu)
        have eq := Finset.card_sdiff (sub u)
        have smaller : (s\hood E s u).card < n := by dsimp [d] at d0; omega
        have restr := ih _ smaller (s\hood E s u) (by omega) rfl
        have mono : ∀ a b : Fin 6, a≤b → countBound a.val≤countBound b.val := by decide
        have m : (s\hood E s u).card≤n-d := by dsimp [d];omega
        exact (card_image_le.trans restr).trans
          (mono ⟨(s\hood E s u).card,by omega⟩ ⟨n-d,by omega⟩ m)
      calc
        _ ≤ _ := card_le_card union
        _ ≤ ∑ u ∈ hood E s v,(images u).card := card_biUnion_le
        _ ≤ ∑ _u ∈ hood E s v,countBound (n-d) := sum_le_sum bound
        _ = d*countBound (n-d) := by simp [d]
        _ ≤ countBound n := small_recurrence (by omega) d0 dn

end
end SparseHalfSuite.Independent
#print axioms SparseHalfSuite.Independent.member
#print axioms SparseHalfSuite.Independent.in_hood
#print axioms SparseHalfSuite.Independent.branch
#print axioms SparseHalfSuite.Independent.small_recurrence
#print axioms SparseHalfSuite.Independent.up_to_five
