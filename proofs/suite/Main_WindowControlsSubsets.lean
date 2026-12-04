import Finite_Half_Check

namespace SparseHalfSuite.CriticalControls.Subsets
open Finset BigOperators
variable {I : Type} [DecidableEq I]

def edges (adj : I→I→Nat) (s : Finset I) := ∑ i∈s, ∑ j∈s, adj i j

omit [DecidableEq I] in
theorem edges_mono (adj : I→I→Nat) {s t : Finset I} (h : s⊆t) : edges adj s≤edges adj t := by
  unfold edges
  apply le_trans (Finset.sum_le_sum fun i (_ : i∈s) =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

def increment (adj : I→I→Nat) (i : I) (s : Finset I) :=
  adj i i+(∑ j∈s,adj i j)+(∑ j∈s,adj j i)

theorem edges_insert (adj : I→I→Nat) (i : I) (s : Finset I) (hi : i∉s) :
    edges adj (insert i s)=edges adj s+increment adj i s := by
  simp only [edges,increment,Finset.sum_insert hi,Finset.sum_add_distrib]
  omega

/-- Verify a lower bound for all subsets of the prescribed cardinality, stopping
when the accumulated edge count or one of the cardinality guards settles a branch. -/
def test (adj : I→I→Nat) (quota bound : Nat) (s : Finset I) (count : Nat) : List I→Bool
  | [] => decide (s.card≠quota ∨ bound≤count)
  | i::rest =>
    if bound≤count ∨ quota<s.card ∨ s.card+rest.length+1<quota then true else
      test adj quota bound s count rest &&
      test adj quota bound (insert i s) (count+increment adj i s) rest

theorem sound (adj : I→I→Nat) (quota bound : Nat) (todo : List I) (s t : Finset I)
    (disj : Disjoint s todo.toFinset) (no : todo.Nodup)
    (good : test adj quota bound s (edges adj s) todo=true)
    (low : s⊆t) (high : t⊆s∪todo.toFinset) (size : t.card=quota) : bound≤edges adj t := by
  induction todo generalizing s with
  | nil =>
    simp only [List.toFinset_nil,Finset.union_empty] at high
    have eq := Finset.Subset.antisymm low high
    subst t
    simpa [test,size] using good
  | cons i rest ih =>
    have hi : i∉s := fun h => Finset.disjoint_left.mp disj h (by simp)
    have disjR : Disjoint s rest.toFinset := Finset.disjoint_left.mpr fun k hk hr =>
      Finset.disjoint_left.mp disj hk (by simp [List.mem_toFinset] at hr ⊢;exact Or.inr hr)
    have absent : i∉rest.toFinset := by simpa using no.notMem
    have noR := no.tail
    simp only [test] at good
    split at good
    next guard =>
      rcases guard with h|h|h
      · exact le_trans h (edges_mono adj low)
      · have := Finset.card_le_card low;omega
      · have hh := Finset.card_le_card high
        have hu := Finset.card_union_le s (i::rest).toFinset
        have hl := List.toFinset_card_le (l:=i::rest)
        simp only [List.length_cons] at hl
        omega
    next _ =>
      simp only [Bool.and_eq_true] at good
      by_cases it : i∈t
      · apply ih (insert i s)
        · exact Finset.disjoint_left.mpr fun k hk hr =>
            (Finset.mem_insert.mp hk).elim (fun eq => absent (eq ▸ hr))
              (fun ks => Finset.disjoint_left.mp disjR ks hr)
        · exact noR
        · rw [edges_insert adj i s hi];exact good.2
        · exact Finset.insert_subset it low
        · simpa [List.toFinset_cons,Finset.union_insert,Finset.insert_union] using high
      · apply ih s disjR noR good.1 low
        intro k hk
        have kh:=high hk
        simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert] at kh ⊢
        rcases kh with ks|eq|kr
        · exact Or.inl ks
        · exact False.elim (it (eq ▸ hk))
        · exact Or.inr kr

#print axioms SparseHalfSuite.CriticalControls.Subsets.edges_mono
#print axioms SparseHalfSuite.CriticalControls.Subsets.edges_insert
#print axioms SparseHalfSuite.CriticalControls.Subsets.sound
end SparseHalfSuite.CriticalControls.Subsets
