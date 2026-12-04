import Rigidity_NeighbourSubstitute
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

abbrev Fibre (φ : I→K) (k : K) := {i : I // φ i=k}

omit [Fintype K] in
theorem fibre_sum (φ : I→K) (k : K) (f : V I) : (∑ i : Fibre φ k,f i)=∑ i with φ i=k,f i :=
  (sum_subtype (univ.filter (fun i=>φ i=k)) (by simp) f).symm

omit [Fintype K] in
theorem fibre_total (φ : I→K) (w : V I) (k : K) : (∑ i : Fibre φ k,w i)=push φ w k := by
  rw [fibre_sum,sum_filter];rfl

def fibreField (E : I→I→Prop) [DecidableRel E] (φ : I→K) (w : V I) (x : I) (k : K) :=
  ∑ y : Fibre φ k,if E x y then w y else 0

theorem fibre_ledger (E : I→I→Prop) [DecidableRel E] (φ : I→K) (w : V I) (x : I) :
    (∑ k,fibreField E φ w x k)=row (matrixOf E) w x := by
  have eq (k : K) : fibreField E φ w x k=push φ (fun i=>if E x i then w i else 0) k :=
    fibre_total φ (fun i=>if E x i then w i else 0) k
  simp only [eq,push_mass,row,matrixOf,ite_mul,one_mul,zero_mul]

omit [Fintype K] in
theorem fibre_miss {E : I→I→Prop} [DecidableRel E] {φ : I→K} {w : V I} {x : I} {k : K}
    (miss : ∀ y,φ y=k → ¬E x y) : fibreField E φ w x k=0 := by
  unfold fibreField;apply sum_eq_zero;intro y _;rw [if_neg (miss _ y.property)]

omit [Fintype K] in
theorem fibre_full {E : I→I→Prop} [DecidableRel E] {φ : I→K} {w : V I} {x : I} {k : K}
    (all : ∀ y,φ y=k → E x y) : fibreField E φ w x k=push φ w k := by
  rw [←fibre_total];apply sum_congr rfl;intro y _;exact if_pos (all _ y.property)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fibre_sum
#print axioms SparseHalfSuite.Graphon.fibre_total
#print axioms SparseHalfSuite.Graphon.fibre_ledger
#print axioms SparseHalfSuite.Graphon.fibre_miss
#print axioms SparseHalfSuite.Graphon.fibre_full

