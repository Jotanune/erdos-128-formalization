import Main_CollectiveExchange
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.Collective
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem star_energy (J : Finset I) (a : I) (aj : a∉J) (f : V I) :
    mass (Star (↑J) a) f=f a*∑ b∈J,f b := by
  classical
  have split (i j : I) : (if Star (↑J) a i j then f i*f j else 0)=
      (if i=a then (if j∈J then f a*f j else 0) else 0)+
      (if j=a then (if i∈J then f a*f i else 0) else 0) := by
    by_cases ia : i=a <;> by_cases ja : j=a <;> by_cases ij : i∈J <;> by_cases jj : j∈J <;>
      simp_all [Star,mul_comm]
  unfold mass
  simp_rw [split,Finset.sum_add_distrib]
  have first : (∑ i,∑ j,if i=a then (if j∈J then f a*f j else 0) else 0)=f a*∑ b∈J,f b := by
    rw [Finset.sum_eq_single a]
    · simp only [eq_self,if_true];rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,mul_sum]
    · intro k _ h;simp [h]
    · simp
  have second : (∑ i,∑ j,if j=a then (if i∈J then f a*f i else 0) else 0)=f a*∑ b∈J,f b := by
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,mul_sum]
  rw [first,second];ring
end
end SparseHalfSuite.Cuts.Collective
#print axioms SparseHalfSuite.Cuts.Collective.star_energy
