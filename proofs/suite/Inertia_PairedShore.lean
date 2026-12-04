import Inertia_InducedPath
import HalfEnergy
open Relation Finset R3Spectral
namespace SparseHalfSuite.PathStructure
noncomputable section
variable {V : Type}

abbrev Remaining {V : Type} (X : Set V) := {i : V // i∉X}
def induced {V : Type} (E : V→V→Prop) (X : Set V) (u v : Remaining X) := E u.val v.val
abbrev Component {U : Type} (R : U→U→Prop) (u : U) := {v : U // ReflTransGen R u v}

theorem component_connected {U : Type} {R : U→U→Prop} (sym : Symmetric R) (u : U)
    (a b : Component R u) : ReflTransGen (fun i j : Component R u=>R i.val j.val) a b := by
  let root : Component R u := ⟨u,.refl⟩
  have lift {v : U} (path : ReflTransGen R u v) :
      ReflTransGen (fun i j : Component R u=>R i.val j.val) root ⟨v,path⟩ := by
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail edge
  exact (ReflTransGen.symmetric (fun _ _ h=>sym h) (lift a.property)).trans (lift b.property)

/-- One cut for each connected component outside X, no internal edges on either shore,
and no site in X adjacent to both shores. Empty shores, also for isolated sites, are legal. -/
def Paired (E : V→V→Prop) (X : Set V) : Prop :=
  ∀ r : Remaining X, ∃ side : Component (induced E X) r → Prop,
    (∀ i j, induced E X i.val j.val → (side i ∧ ¬side j) ∨ (¬side i ∧ side j)) ∧
    ∀ x∈X, ∀ i j,side i → ¬side j → E x i.val.val → ¬E x j.val.val

theorem paired_of_no_path (E : V→V→Prop) (X : Set V) (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (no : NoInducedFour (induced E X)) : Paired E X := by
  classical
  intro r
  let C := Component (induced E X) r
  let R : C→C→Prop := fun i j=>E i.val.val j.val.val
  haveI : Nonempty C := ⟨⟨r,.refl⟩⟩
  have closed : NoInducedFour R := by
    intro a b c d ac ad bd ab bc cd nac nad nbd
    exact no a.val b.val c.val d.val (fun h=>ac (Subtype.ext h))
      (fun h=>ad (Subtype.ext h)) (fun h=>bd (Subtype.ext h)) ab bc cd nac nad nbd
  have symR : Symmetric R := fun _ _ h=>sy h
  have irR : Irreflexive R := fun i=>ir i.val.val
  have tfR : TriangleFree R := fun i j k=>tf i.val.val j.val.val k.val.val
  have connected (i j : C) : ReflTransGen R i j :=
    component_connected (R:=induced E X) (fun _ _ h=>sy h) r i j
  rcases connected_classification symR irR tfR closed connected with ⟨u,single⟩|⟨side,_,_,edges⟩
  · refine ⟨fun _=>False,?_,?_⟩
    · intro i j h
      exact False.elim (irR i ((show j=i from (single j).trans (single i).symm) ▸ h))
    · intro _ _ _ _ no
      exact no.elim
  · refine ⟨side,fun i j h=>(edges i j).mp h,?_⟩
    intro x _ i j hi hj xi xj
    have ij := (edges i j).mpr (Or.inl ⟨hi,hj⟩)
    exact tf x i.val.val j.val.val xi ij (sy xj)

/-- The external rational paired-shore certificate, stated for arbitrary finite weights. -/
def PairedBound : Prop := ∀ (I : Type) [Fintype I] (E : I→I→Prop) [DecidableRel E],
  Symmetric E → Irreflexive E → TriangleFree E → ∀ (w : R3Spectral.V I) (X : Set I),
    (∀ i∈X,∀ j∈X,¬E i j) → Paired E X → capacities w →
    beta (fun i j=>if E i j then 1 else 0) w≤1/50

theorem remaining_contains_path [Fintype V] (E : V→V→Prop) [DecidableRel E] (X : Set V)
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (indep : ∀ i∈X,∀ j∈X,¬E i j) (w : R3Spectral.V V) (hw : capacities w) (external : PairedBound)
    (strict : 1/50<beta (fun i j=>if E i j then 1 else 0) w) :
    ∃ a b c d : Remaining X,a≠c ∧ a≠d ∧ b≠d ∧ induced E X a b ∧ induced E X b c ∧
      induced E X c d ∧ ¬induced E X a c ∧ ¬induced E X a d ∧ ¬induced E X b d := by
  classical
  by_contra absent
  have no : NoInducedFour (induced E X) := by
    intro a b c d ac ad bd ab bc cd nac nad nbd
    exact absent ⟨a,b,c,d,ac,ad,bd,ab,bc,cd,nac,nad,nbd⟩
  exact (not_le_of_gt strict) (external V E sy ir tf w X indep (paired_of_no_path E X sy ir tf no) hw)
end
end SparseHalfSuite.PathStructure
#print axioms SparseHalfSuite.PathStructure.component_connected
#print axioms SparseHalfSuite.PathStructure.paired_of_no_path
#print axioms SparseHalfSuite.PathStructure.remaining_contains_path
