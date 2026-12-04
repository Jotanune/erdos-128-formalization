import Main_CubicKernel
import Inertia_IndependentGlue
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def edgeMean (A : M I) (a : V I) := average (fun p : I×I=>a p.1*a p.2*A p.1 p.2)

theorem edge_left (A : M I) (a f : V I) :
    edgeMean A a (fun p=>f p.1)=average a (fun i=>row A a i*f i) := by
  change (∑ p : I×I,a p.1*a p.2*A p.1 p.2*f p.1)=_
  rw [Fintype.sum_prod_type]
  change _=∑ i,a i*((∑ j,A i j*a j)*f i)
  apply sum_congr rfl;intro i _
  rw [sum_mul,mul_sum];apply sum_congr rfl;intro j _;ring

theorem edge_swap (A : M I) (sy : symm A) (a : V I) (F : V (I×I)) :
    edgeMean A a (fun p=>F p.swap)=edgeMean A a F := by
  change (∑ p : I×I,a p.1*a p.2*A p.1 p.2*F p.swap)=∑ p : I×I,a p.1*a p.2*A p.1 p.2*F p
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm];apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;rw [sy j i];change a j*a i*A i j*F (i,j)=a i*a j*A i j*F (i,j);ring

theorem edge_right (A : M I) (sy : symm A) (a f : V I) :
    edgeMean A a (fun p=>f p.2)=average a (fun i=>row A a i*f i) :=
  (edge_swap A sy a (fun p=>f p.1)).trans (edge_left A a f)

theorem edge_constant (A : M I) (a : V I) (c : ℝ) :
    edgeMean A a (fun _=>c)=c*average a (row A a) := by
  rw [edge_left A a (fun _=>c)]
  change (∑ i,a i*(row A a i*c))=c*∑ i,a i*row A a i
  rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem edge_integral (A : M I) (a f : V I) :
    edgeMean A a (fun p=>f p.1*f p.2)=form A (fun i=>a i*f i) (fun i=>a i*f i) := by
  change (∑ p : I×I,a p.1*a p.2*A p.1 p.2*(f p.1*f p.2))=_
  rw [Fintype.sum_prod_type];unfold form row;simp_rw [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem common_triangle_zero (A : M I) (tf : R4Sphere.TF A) (a : V I) :
    edgeMean A a (fun p=>average a (fun v=>A v p.1*A v p.2))=0 := by
  change (∑ p : I×I,a p.1*a p.2*A p.1 p.2*(∑ v,a v*(A v p.1*A v p.2)))=0
  apply sum_eq_zero;intro p _;rw [mul_sum];apply sum_eq_zero;intro v _
  have triangle := tf.triangle p.1 p.2 v
  rw [tf.symmetry p.2 v] at triangle
  linear_combination (a p.1*a p.2*a v)*triangle
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.edge_left
#print axioms SparseHalfSuite.CubicLaw.edge_right
#print axioms SparseHalfSuite.CubicLaw.edge_swap
#print axioms SparseHalfSuite.CubicLaw.edge_constant
#print axioms SparseHalfSuite.CubicLaw.edge_integral
#print axioms SparseHalfSuite.CubicLaw.common_triangle_zero
