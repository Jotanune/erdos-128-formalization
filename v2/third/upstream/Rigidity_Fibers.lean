import Rigidity_CoreLabels
import Rigidity_RotationHalf
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem stable_threshold (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (input : DiscreteCompletion) {w : V I}
    (hw : capacities w) (bad : 23/1000≤beta (matrixOf E) w) (s : Finset I) (ind : Independent E s) :
    value w s≤379/1000 := by
  by_contra! h
  by_cases big : 1/2≤value w s
  · have := large_independent hw s ind big;linarith
  · have bound := completion_interior input E sy ir tf hw s ind (by linarith) (le_of_not_ge big)
    have z := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤value w s-121/1000 by linarith)
    nlinarith only [bad,bound,z]

theorem fiber_total (w : V I) (s : Finset I) (c : I→Fin 5) {g : ℝ} (gval : value w s=g) :
    (∑ k,∑ v,fiber w s c k v)=g := by
  rw [sum_comm]
  have sum v : (∑ k,fiber w s c k v)=shore w s v := by
    by_cases h : v∈s <;> simp [fiber,shore,h]
  simp_rw [sum];simpa [shore,value,sum_ite_mem] using gval

theorem fiber_nonedges (E : I→I→Prop) [DecidableRel E] (w : V I) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4) (k l : Fin 5)
    (non : l≠k+1 ∧ l≠k+4) : form (matrixOf E) (fiber w s c k) (fiber w s c l)=0 := by
  unfold form row
  have zero i : fiber w s c k i*(∑ j,matrixOf E i j*fiber w s c l j)=0 := by
    by_cases a : i∈s ∧ c i=k
    · have inner j : matrixOf E i j*fiber w s c l j=0 := by
        by_cases b : j∈s ∧ c j=l
        · have absent : ¬ E i j := by
            intro edge;have h := edges i a.1 j b.1 edge;rw [a.2,b.2] at h;exact h.elim non.1 non.2
          simp [matrixOf,absent]
        · simp [fiber,b]
      simp [inner]
    · simp [fiber,a]
  simp [zero]

omit [Fintype I] in
theorem two_fibers (E : I→I→Prop) [DecidableRel E] (w : V I) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4) (k l : Fin 5)
    (different : k≠l) (non : l≠k+1 ∧ l≠k+4) :
    let t := s.filter (fun v=>c v=k ∨ c v=l)
    Independent E t ∧ shore w t=fun v=>fiber w s c k v+fiber w s c l v := by
  refine ⟨?_,?_⟩
  · intro i hi j hj e
    obtain ⟨is,hi⟩ := mem_filter.mp hi;obtain ⟨js,hj⟩ := mem_filter.mp hj
    have d := edges i is j js e;omega
  · funext i
    by_cases h : i∈s <;> by_cases q : c i=k <;> by_cases r : c i=l
    all_goals first | exact False.elim (different (q.symm.trans r)) | simp [shore,fiber,h,q,r,different,different.symm]

theorem pair_mass_bound (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (input : DiscreteCompletion) {w : V I}
    (hw : capacities w) (bad : 23/1000≤beta (matrixOf E) w) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4) (k l : Fin 5)
    (different : k≠l) (non : l≠k+1 ∧ l≠k+4) :
    (∑ v,fiber w s c k v)+(∑ v,fiber w s c l v)≤379/1000 := by
  let t := s.filter (fun v=>c v=k ∨ c v=l)
  obtain ⟨ind,formEq⟩ := two_fibers E w s c edges k l different non
  have val := stable_threshold E sy ir tf input hw bad t ind
  have mass := congrArg (fun f : V I=>∑ i,f i) formEq
  change (∑ i,shore w t i)=∑ i,(fiber w s c k i+fiber w s c l i) at mass
  simp only [shore,sum_ite_mem,univ_inter,sum_add_distrib] at mass
  change (∑ i∈t,w i)≤_ at val
  linarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.stable_threshold
#print axioms SparseHalfSuite.Deletion.fiber_total
#print axioms SparseHalfSuite.Deletion.fiber_nonedges
#print axioms SparseHalfSuite.Deletion.two_fibers
#print axioms SparseHalfSuite.Deletion.pair_mass_bound
