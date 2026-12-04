import Inertia_PathForest
import Inertia_InterfaceMass
import Inertia_SplitLaw
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open PentagonForest Cuts Deletion
noncomputable section

abbrev Draw := Fin 5×Bool
def uniformTen : V Draw := fun _=>1/10

theorem ten_mean (f : Draw→ℝ) : average uniformTen f=(∑ k,(f (k,false)+f (k,true)))/10 := by
  change (∑ z : Draw,1/10*f z)=_
  rw [Fintype.sum_prod_type];simp only [Fintype.sum_bool];simp only [mul_add,div_eq_mul_inv,sum_add_distrib,←mul_sum];ring

theorem ten_law : capacities uniformTen := by
  refine ⟨fun _=>by norm_num [uniformTen],?_⟩
  simp [uniformTen,Fintype.card_prod]

structure PathGraph {n : ℕ} (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) : Prop where
  sym : ∀ i j,E i j=E j i
  triangle : ∀ u v z,E u v=true → E v z=true → E z u=true → False
  rim : ∀ i (a : Fin 5),E (i,a) (i,a+1)=true
  core : ∀ i s t,binaryGraph E (i,s) (i,t)≤modelKernel s t
  near : ∀ (i j : Fin n) s t,i≠j → E (i,s) (j,t)=true → i.val+1=j.val ∨ j.val+1=i.val

theorem path_law {n : ℕ} (p : V (Fin n)) (hp : capacities p)
    (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) (path : PathGraph E) :
    ∃ f : Draw→V (Fin n×Fin 5),Centered (binaryGraph E) (fun v=>p v.1/5) uniformTen f := by
  obtain ⟨f,half,center,cost,_⟩ := path_halves p hp E path.sym path.triangle path.rim path.core path.near
  refine ⟨fun z=>f z.1 z.2,fun z=>half _ _,fun i=>?_,?_⟩
  · rw [ten_mean];exact center i
  · rw [ten_mean];exact cost

/-- Two paths of uniform pentagons joined across a physical cut.  The budget is imposed
on the masses of the incident pieces before any choice of halves. -/
theorem physical_path_cut {n k : ℕ} (p : V (Fin n)) (q : V (Fin k))
    (hp : capacities p) (hq : capacities q)
    (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) (F : (Fin k×Fin 5)→(Fin k×Fin 5)→Bool)
    (e : PathGraph E) (f : PathGraph F) (R : (Fin n×Fin 5)→(Fin k×Fin 5)→Bool)
    (B : Fin n→Fin k→Bool) (near : ∀ i j s t,R (i,s) (j,t)=true → B i j=true)
    (triangle : ∀ a b c,R a b=true → F b c=true → R a c=true → False)
    (budget : (∑ i,∑ j,p i*q j*bit (B i j))≤2/5)
    {a b : ℝ} (a0 : 0≤a) (b0 : 0≤b) (total : a+b=1) :
    let A := blockGraph (binaryGraph E) (binaryGraph F) (fun i j=>bit (R i j))
    let w := mixedMass a b (fun i : Fin n×Fin 5=>p i.1/5) (fun j : Fin k×Fin 5=>q j.1/5)
    ∃ g : Draw×Draw→V ((Fin n×Fin 5)⊕(Fin k×Fin 5)),
      Centered A w (productLaw uniformTen uniformTen) g ∧ beta A w≤1/50 := by
  intro A w
  have symmetry {N : Type} (D : (N×Fin 5)→(N×Fin 5)→Bool) (sy : ∀ i j,D i j=D j i) :
      symm (binaryGraph D) := by intro i j;unfold binaryGraph;rw [sy]
  have crossing := crossing_mass p q hp.1 hq.1 B R (fun i j s t pair=>
    triangle (i,s) (j,t) (j,t+1) pair.1 (f.rim j t) pair.2) near budget
  obtain ⟨l,hl⟩ := path_law p hp E e
  obtain ⟨r,hr⟩ := path_law q hq F f
  exact independent_sides A (block_symmetry _ _ _ (symmetry E e.sym) (symmetry F f.sym))
    _ _ uniformTen uniformTen (forest_capacity p hp) (forest_capacity q hq) ten_law ten_law l r hl hr crossing a0 b0 total
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.ten_mean
#print axioms SparseHalfSuite.PentagonGluing.ten_law
#print axioms SparseHalfSuite.PentagonGluing.path_law
#print axioms SparseHalfSuite.PentagonGluing.physical_path_cut

