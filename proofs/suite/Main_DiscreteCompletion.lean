import Main_CompletionEnvelope
import Uniform_Halves
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows Regular
noncomputable section

/-- At even uniform order an extreme optimum occupies an ordinary set of half the vertices. -/
theorem even_ordinary_optimum {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : M I} (sy : symm A) (diag : ∀ i,A i i=0) (nn : ∀ i j,0≤A i j)
    (ev : Even (Fintype.card I)) : ∃ h : Finset I, 2*h.card=Fintype.card I ∧
      energy A (shore (uniform I) h)=beta A (uniform I) := by
  classical
  obtain ⟨r,cap,mass,one,ef⟩ := lattice_optimum sy diag nn
  let h := univ.filter (fun i=>r i=2)
  have dig i : r i=0 ∨ r i=2 := by
    by_contra hn
    have hi : r i=1 := by have := cap i;omega
    have f (j : I) : r j=(if j∈h then 2 else 0)+(if j=i then 1 else 0) := by
      by_cases same : j=i
      · subst j;simp [h,hi]
      · have h1 : r j≠1 := fun hh=>same (one j i hh hi)
        have := cap j
        have hh : r j=0 ∨ r j=2 := by omega
        rcases hh with hh|hh <;> simp [h,same,hh]
    have z := Finset.sum_congr (s₁:=univ) rfl (fun j _=>f j)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
      Finset.sum_const,Finset.sum_ite_eq',Finset.mem_univ,if_true,nsmul_eq_mul] at z
    obtain ⟨b,hb⟩ := ev
    change (∑ j,r j)=h.card*2+1 at z
    omega
  have full i : r i=if i∈h then 2 else 0 := by rcases dig i with he|he <;> simp [h,he]
  have z := Finset.sum_congr (s₁:=univ) rfl (fun j _=>full j)
  simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul] at z
  change (∑ j,r j)=h.card*2 at z
  refine ⟨h,by omega,?_⟩
  rw [ef]
  congr 1
  funext i
  have p : 0<orderR I := by exact_mod_cast Fintype.card_pos
  rcases dig i with d|d <;> simp [shore,h,d,uniform]
  field_simp

/-- The ordinary finite completion input follows from the weighted construction and parity. -/
theorem discrete_completion_proved : DiscreteCompletion := by
  intro I _ _ _ E _ sy ir tf ev s ind maximal lo hi
  have p : 0<orderR I := by exact_mod_cast Fintype.card_pos
  have top t (it : Independent E t) : value (uniform I) t≤value (uniform I) s := by
    rw [uniform_value,uniform_value]
    exact div_le_div_of_nonneg_right (by exact_mod_cast maximal t it) p.le
  have paid := upper_completion_greedy sy ir tf uniform_capacity s ind top lo hi
  obtain ⟨h,hh,eq⟩ := even_ordinary_optimum (A:=matrixOf E) (Deletion.matrix_triangle E sy ir tf).symmetry
    (fun i=>by simp [matrixOf,ir i]) (fun i j=>by dsimp [matrixOf];split <;> norm_num) ev
  exact ⟨h,hh,eq.le.trans paid⟩
end
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.even_ordinary_optimum
#print axioms SparseHalfSuite.Completion.discrete_completion_proved
