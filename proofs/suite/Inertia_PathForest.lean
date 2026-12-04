import Inertia_PhysicalForest
import Inertia_PathOrder
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest
open Deletion
noncomputable section
theorem path_halves {n : ℕ} (p : V (Fin n)) (hp : capacities p)
    (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) (sy : ∀ i j,E i j=E j i)
    (tf : ∀ u v z,E u v=true → E v z=true → E z u=true → False)
    (pent : ∀ i (a : Fin 5),E (i,a) (i,a+1)=true)
    (core : ∀ i s t,binaryGraph E (i,s) (i,t)≤modelKernel s t)
    (near : ∀ (i j : Fin n) s t,i≠j → E (i,s) (j,t)=true → i.val+1=j.val ∨ j.val+1=i.val) :
    let w (v : Fin n×Fin 5) := p v.1/5
    ∃ f : Fin 5→Bool→V (Fin n×Fin 5),(∀ k t,f k t∈halves w) ∧
      (∀ v,(∑ k,(f k false v+f k true v))/10=w v/2) ∧
      (∑ k,(energy (binaryGraph E) (f k false)+energy (binaryGraph E) (f k true)))/10≤1/50 ∧ beta (binaryGraph E) w≤1/50 := by
  have inhabited : (univ : Finset (Fin n)).Nonempty := by
    by_contra no
    have e := Finset.not_nonempty_iff_eq_empty.mp no
    have sum := hp.2;rw [e] at sum;norm_num at sum
  obtain ⟨r,_,largest⟩ := Finset.exists_max_image (univ : Finset (Fin n)) p inhabited
  exact physical_forest (pathRoot r) E p hp sy tf pent core
    (fun i j s t diff edge=>path_parent r i j (near i j s t diff edge)) (fun i=>largest i (mem_univ i))
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.path_halves

