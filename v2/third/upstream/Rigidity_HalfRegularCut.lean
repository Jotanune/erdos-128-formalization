import Rigidity_NeighbourSubstitute
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- At half the total mass the two neighbourhoods of every edge exhaust
the induced subgraph. Positivity turns equality of masses into equality
of the actual vertex sets. -/
theorem complementary_neighbours (sy : Symmetric E) (tf : TriangleFree E) (w : V I) (pos : ∀ i,0<w i)
    (S : Finset I) (deg : ∀ v∈S,(∑ x∈S.filter (E v),w x)=value w S/2)
    {u v : I} (hu : u∈S) (hv : v∈S) (edge : E u v) (x : I) (hx : x∈S) : E v x ↔ ¬E u x := by
  let L:=S.filter (E u);let R:=S.filter (E v)
  have no (i : I) : ¬(E u i ∧ E v i):=fun h=>tf u v i edge h.2 (sy h.1)
  have dis : Disjoint L R := by apply Finset.disjoint_left.mpr;intro j a b;exact no _ ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  have within : L∪R⊆S:=union_subset (filter_subset _ _) (filter_subset _ _)
  have cover : L∪R=S := by
    apply subset_antisymm within
    intro i hi;by_contra miss
    have bill : (∑ j∈insert i (L∪R),w j)≤value w S :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hi within) (fun j _ _=>(pos j).le)
    rw [sum_insert miss,sum_union dis] at bill
    have l:=deg u hu;have r:=deg v hv
    change (∑ j∈L,w j)=value w S/2 at l;change (∑ j∈R,w j)=value w S/2 at r;linarith only [bill,l,r,pos i]
  constructor
  · intro rv lu;exact no x ⟨lu,rv⟩
  · intro lu;have hit : x∈L∪R:=cover.symm ▸ hx
    rcases mem_union.mp hit with hl|hr
    · exact False.elim (lu (mem_filter.mp hl).2)
    · exact (mem_filter.mp hr).2

theorem half_regular_edges (sy : Symmetric E) (tf : TriangleFree E) (w : V I) (pos : ∀ i,0<w i)
    (S : Finset I) (deg : ∀ v∈S,(∑ x∈S.filter (E v),w x)=value w S/2)
    {u v : I} (hu : u∈S) (hv : v∈S) (edge : E u v) :
    ∀ x∈S,∀ y∈S,E x y ↔ ¬(E u x ↔ E u y) := by
  have neigh:=complementary_neighbours sy tf w pos S deg hu hv edge
  intro x hx y hy;by_cases loc : E u x
  · have eq:=complementary_neighbours sy tf w pos S deg hu hx loc y hy
    simpa [loc] using eq
  · have vx:=(neigh x hx).mpr loc
    have eq:=complementary_neighbours sy tf w pos S deg hv hx vx y hy
    rw [neigh y hy] at eq
    simpa [loc] using eq
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.complementary_neighbours
#print axioms SparseHalfSuite.Graphon.half_regular_edges

