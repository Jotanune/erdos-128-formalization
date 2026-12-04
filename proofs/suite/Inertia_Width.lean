import Inertia_TreeBags
open Finset R3Spectral
namespace SparseHalfSuite.TreeBags
open Minimum PathStructure Independent
noncomputable section

/-- Adding any missing edge makes a triangle on the given support. -/
def EdgeMax {I : Type} (E : I→I→Prop) : Prop :=
  ∀ a b,a≠b → ¬E a b → ∃ u,E a u ∧ E b u

/-- The separator lemma in its minimum-order corollary, for the original
edge-maximal support. Its conclusion only concerns separations with an edge on both sides. -/
def MinimumSeparatorLemma : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (E : I→I→Prop) [DecidableRel E],
    Symmetric E → Irreflexive E → TriangleFree E → EdgeMax E →
    MinimalOrder (Fintype.card I) → ∀ w : V I,capacities w →
    (∀ i,0<w i) → 1/50<beta (matrixOf E) w → Unsplit E

def SmallHostBound : Prop := ∀ (I : Type) [Fintype I] (E : I→I→Prop) [DecidableRel E],
    Symmetric E → Irreflexive E → TriangleFree E → Fintype.card I≤11 →
    ∀ w : V I,capacities w → beta (matrixOf E) w≤1/50

/-- For every rooted tree decomposition, at least one bag has six or more vertices,
the definition of the lower bound five on treewidth. -/
theorem treewidth_five {I T : Type} [Fintype I] [DecidableEq I] [PartialOrder T]
    {E : I→I→Prop} [DecidableRel E] (sym : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maximality : EdgeMax E) (minOrder : MinimalOrder (Fintype.card I))
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i) (bad : 1/50<beta (matrixOf E) w)
    (sep : MinimumSeparatorLemma) (hosts : SmallHostBound) (de : Decomp E T) :
    ∃ t,6≤(de.bag t).card := by
  classical
  by_contra! bounded
  have narrow t : (de.bag t).card≤5 := by have := bounded t;omega
  have paths := fun a b=>three_edge_path sym ir tf hw bad minOrder (a:=a) (b:=b)
  have impossible (s : Finset I) (cov : ∀ i j,E i j → i∈s ∨ j∈s) (k : s.card≤5) : False :=
    (not_le_of_gt bad) (hosts I E sym ir tf (cover_order sym ir tf paths s cov k) w hw)
  by_cases yes : ∃ a b,E a b
  · obtain ⟨t,cov⟩ := cover_bag de narrow (sep I E sym ir tf maximality minOrder w hw positive bad) yes
    exact impossible _ cov (narrow t)
  · exact impossible ∅ (fun i j e=>(yes ⟨i,j,e⟩).elim) (by simp)

end
end SparseHalfSuite.TreeBags
#print axioms SparseHalfSuite.TreeBags.treewidth_five
