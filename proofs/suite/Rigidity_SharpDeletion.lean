import Rigidity_FiberWindow
import Rigidity_RotationEquality
import Rigidity_ParityModel
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem tight_deletion (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (S : Finset I)
    (initial : I→Fin 5) (graph : ∀ i∈S,∀ j∈S,E i j → linked (initial i) (initial j))
    (small : (∑ i,shore w Sᶜ i)≤1/150) (bad : 1/50≤beta (matrixOf E) w) :
    beta (matrixOf E) w=1/50 ∧ ∃ c : I→Fin 5,(∀ i∈S,c i=initial i) ∧ (∀ j,push c w j=1/5) ∧
      ∀ i j,0<w i → 0<w j → (E i j ↔ linked (c i) (c j)) := by
  let A := matrixOf E
  let h := ∑ i,shore w Sᶜ i
  have tr := matrix_triangle E sy ir tf
  obtain ⟨single,_⟩ := core_window E sy ir tf ext hw bad S initial graph
  have lim j : 29/150≤∑ v,slice initial (shore w S) j v := by linarith only [(single j).1,small]
  have comp i (si : i∈S) j (sj : j∈S) (on : A i j=1) := graph i si j sj
    (by by_contra off;simp [A,matrixOf,off] at on)
  obtain ⟨c,keep,budget⟩ := choose_model A tr hw S initial comp small lim
  have compatible i (si : i∈S) j (sj : j∈S) (ed : E i j) : linked (c i) (c j) := by
    rw [keep i si,keep j sj];exact graph i si j sj ed
  obtain ⟨s0,sp⟩ := core_window E sy ir tf ext hw bad S c compatible
  obtain ⟨m0,mp⟩ := extended_window w hw S c s0 sp
  let m := push c w
  let r (i : Fin 5) := (1/2-(m i+m (i+3)))/m (i+1)
  have interval i : 7/16≤r i ∧ r i≤17/29 :=
    rotation_fractions small (m0 (i+1)).1 (m0 (i+1)).2 (mp i).1 (mp i).2
  have q i : r i*m (i+1)=1/2-m i-m (i+3) := by
    have pos : 0<m (i+1) := by linarith only [(m0 (i+1)).1,small]
    dsimp only [r];rw [div_mul_cancel₀ _ pos.ne'];ring
  obtain ⟨eq,missing,extra,masses⟩ := equality_budget A tr hw c r
    (fun i=>(interval i).1) (fun i=>(interval i).2) q budget bad
  refine ⟨eq,c,keep,masses,?_⟩
  intro i j wi wj
  have k := positive_entry (defect_properties A tr c).2.2.1 hw.1 missing i j wi wj
  have b := positive_entry (fun u v=>((defect_properties A tr c).2.2.2 u v).1) hw.1 extra i j wi wj
  by_cases link : linked (c i) (c j) <;> by_cases edge : E i j
  all_goals simp [absent,added,A,matrixOf,link,edge] at *

omit [DecidableEq I] in
theorem model_identification (c : I→Fin 5) (E : I→I→Prop) [DecidableRel E] {w : V I} (hw : capacities w)
    (full : ∀ i j,E i j ↔ linked (c i) (c j)) (mass : ∀ j,push c w j=1/5) : beta (matrixOf E) w=1/50 := by
  have standard : ∀ i j : Fin 5,(FiniteCheck.Pentagon.adjacent i j=true ↔ linked i j) := by decide
  have matrix : matrixOf E=fun i j=>FiniteCheck.realMatrix FiniteCheck.Pentagon.adjacent (c i) (c j) := by
    funext i j
    by_cases edge : E i j
    · simp [matrixOf,FiniteCheck.realMatrix,edge,(standard _ _).mpr ((full i j).mp edge)]
    · have off : FiniteCheck.Pentagon.adjacent (c i) (c j)=false := by
        cases e : FiniteCheck.Pentagon.adjacent (c i) (c j)
        · rfl
        · exact False.elim (edge ((full _ _).mpr ((standard _ _).mp e)))
      simp [matrixOf,FiniteCheck.realMatrix,edge,off]
  rw [matrix];apply ParityModel.pentagon_reciprocal c hw
  funext j;rw [mass];norm_num [Regular.uniform,Regular.orderR]

theorem sharp_radius (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (S : Finset I) (initial : I→Fin 5) (graph : ∀ i∈S,∀ j∈S,E i j → linked (initial i) (initial j))
    (small : (∑ i,shore w Sᶜ i)≤1/150) :
    beta (matrixOf E) w≤1/50 ∧ (beta (matrixOf E) w=1/50 ↔
      ∃ c : I→Fin 5,(∀ j,push c w j=1/5) ∧ ∀ i j,E i j ↔ linked (c i) (c j)) := by
  have atLimit := tight_deletion E sy ir tf ext hw S initial graph small
  refine ⟨le_of_not_gt (fun h=>h.ne (atLimit h.le).1.symm),?_,?_⟩
  · intro equality
    obtain ⟨c,_,m,g⟩ := (atLimit equality.ge).2
    exact ⟨c,m,fun i j=>g i j (positive i) (positive j)⟩
  · rintro ⟨c,m,g⟩;exact model_identification c E hw g m
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.tight_deletion
#print axioms SparseHalfSuite.Deletion.model_identification
#print axioms SparseHalfSuite.Deletion.sharp_radius
