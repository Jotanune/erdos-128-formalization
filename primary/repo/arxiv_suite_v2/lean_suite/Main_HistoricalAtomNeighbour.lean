import Main_DiscreteCompletion
import Main_RegionalSections
open Finset R3Spectral
namespace SparseHalfSuite.HeavyFibre
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut Completion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem dense_core (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {r : V I}
    (law : capacities r) {t : ℝ} (total : energy (matrixOf E) r=t) (high : 3/16<t) (low : t≤1/4) :
    beta (matrixOf E) r≤t/2-2*t^2 := by
  classical
  haveI : Nonempty I:=by
    by_contra! no
    haveI : IsEmpty I:=⟨fun i=>no ⟨i⟩⟩
    have zero:=law.2;simp at zero
  let K:=matrixOf E
  obtain ⟨i,_,best⟩:=exists_max_image (univ : Finset I) (row K r) univ_nonempty
  have bound:=sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (best j (mem_univ _)) (law.1 j))
  rw [←sum_mul,law.2,one_mul] at bound
  let R:=traceRow E univ i
  have mem:=trace_independent sy tf univ i
  have val : row K r i=value r R:=by
    simpa only [show shore r univ=r by funext j;simp [shore],R] using (row_on_set (E:=E) r univ i)
  rw [val] at bound;change form K r r≤value r R at bound
  change form K r r/2=t at total
  have big : 2*t≤value r R:=by linarith
  by_cases full : 1/2≤value r R
  · have zero:=large_independent law R mem full
    nlinarith only [zero,mul_nonneg (show 0≤t by linarith) (show 0≤1/2-2*t by linarith)]
  have paid:=completion_interior discrete_completion_proved E sy ir tf law R mem
    (by linarith only [big,high]) (le_of_not_ge full)
  have rem:=mul_nonneg (sub_nonneg.mpr big) (show 0≤value r R+2*t-1/2 by linarith)
  nlinarith only [paid,rem]

theorem trace_budget (sy : Symmetric E) (tf : TriangleFree E) (w : V I) {a : ℝ}
    (upper : ∀ F,Independent E F→value w F≤a) (Z C : Finset I) (iz : Independent E Z)
    (dis : Disjoint Z C) (separate : ∀ i∈Z,∀ j∈C,¬ E i j) (v : I) :
    row (matrixOf E) (shore w C) v≤a-value w Z := by
  let N:=traceRow E C v
  have incl : N⊆C:=fun _ hj=>(mem_filter.mp hj).1
  have dn : Disjoint Z N:=dis.mono_right incl
  have indep : Independent E (Z∪N) := by
    intro i hi j hj
    rcases mem_union.mp hi with i1|i2 <;> rcases mem_union.mp hj with j1|j2
    · exact iz i i1 j j1
    · exact separate i i1 j (incl j2)
    · exact fun edge=>separate j j1 i (incl i2) (sy edge)
    · exact trace_independent sy tf C v i i2 j j2
  have cap:=upper _ indep
  unfold value at cap;rw [sum_union dn] at cap
  rw [row_on_set];change value w N≤a-value w Z;unfold value;linarith only [cap]

end
end SparseHalfSuite.HeavyFibre
#print axioms SparseHalfSuite.HeavyFibre.dense_core
#print axioms SparseHalfSuite.HeavyFibre.trace_budget
