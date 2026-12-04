import Inertia_Independent
open Finset
namespace SparseHalfSuite.Independent
open Minimum PathStructure
noncomputable section
variable {I : Type} [DecidableEq I]

theorem extend_stable {E : I→I→Prop} (sym : Symmetric E) (ir : Irreflexive E)
    {s a : Finset I} (sub : a⊆s) (ha : stable E a) :
    ∃ t∈family E s,a⊆t := by
  classical
  let choices := s.powerset.filter fun t=>a⊆t ∧ stable E t
  have yes : a∈choices := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,ha⟩
  obtain ⟨t,tOK,big⟩ := exists_max_image choices Finset.card ⟨a,yes⟩
  obtain ⟨ts,at',ht⟩ := mem_filter.mp tOK
  refine ⟨t,member.mpr ⟨mem_powerset.mp ts,ht,?_⟩,at'⟩
  intro i hi missing
  by_contra! no
  have can : insert i t∈choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp ts)),
      at'.trans (subset_insert _ _),?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with ex|mx <;> rcases mem_insert.mp hy with ey|my
    · rw [ex,ey]; exact ir _
    · rw [ex]; exact no _ my
    · rw [ey]; exact fun h=>(no _ mx) (sym h)
    · exact ht _ mx _ my
  have too := big _ can
  rw [card_insert_of_notMem missing] at too
  omega

variable [Fintype I]

theorem cover_order {E : I→I→Prop} (sym : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (paths : ∀ a b,a≠b → ¬E a b → Three E a b)
    (s : Finset I) (cover : ∀ i j,E i j → i∈s ∨ j∈s) (size : s.card≤5) :
    Fintype.card I ≤ 11 := by
  classical
  let T := {i : I // i∉s}
  let neighbors (u : T) := s.filter (E u.val)
  have extend (u : T) : ∃ t∈family E s,neighbors u⊆t := by
    apply extend_stable sym ir (filter_subset _ _)
    intro i hi j hj ij
    exact tf _ _ _ (mem_filter.mp hi).2 ij (sym (mem_filter.mp hj).2)
  choose f mf incidence using extend
  let phi (u : T) : {t : Finset I // t∈family E s} := ⟨f u,mf u⟩
  have inj : Function.Injective phi := by
    intro a b eq
    by_contra diff
    have ne : a.val≠b.val := fun same=>diff (Subtype.ext same)
    have non : ¬ E a.val b.val := fun e=>(cover _ _ e).elim a.property b.property
    obtain ⟨x,y,ax,xy,yb⟩ := paths _ _ ne non
    have xs := (cover _ _ ax).resolve_left a.property
    have ys := (cover _ _ yb).resolve_right b.property
    have xa := incidence a (mem_filter.mpr ⟨xs,ax⟩)
    have yB := incidence b (mem_filter.mpr ⟨ys,sym yb⟩)
    have same : f a=f b := congrArg Subtype.val eq
    exact (member.mp (mf b)).2.1 x (same ▸ xa) y yB xy
  have bound := Fintype.card_le_of_injective phi inj
  change Fintype.card {i // i∉s} ≤ _ at bound
  rw [Fintype.card_subtype_compl, Fintype.card_coe,Fintype.card_coe] at bound
  have six : countBound s.card≤6 := by
    generalize s.card=k at size ⊢
    interval_cases k <;> decide
  have num := up_to_five sym s size
  omega

end
end SparseHalfSuite.Independent
#print axioms SparseHalfSuite.Independent.extend_stable
#print axioms SparseHalfSuite.Independent.cover_order
