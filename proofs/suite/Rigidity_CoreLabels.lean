import Rigidity_LabelCost
import Rigidity_ExteriorIndependent
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def fiber (w : V I) (s : Finset I) (c : I→Fin 5) (k : Fin 5) (v : I) := if v∈s ∧ c v=k then w v else 0
def labelSet (k l : I→Fin 5) (j : Fin 5) := univ.filter (fun v=>j=k v ∨ j=l v)

omit [Fintype I] in
theorem core_indicator (w : V I) (s : Finset I) (c : I→Fin 5) (j : Fin 5) (v : I) :
    coreMark (fiber w s c) j v=(if v∈s ∧ (j=c v+1 ∨ j=c v+4) then w v else 0) := by
  have ha : c v=j+4 ↔ j=c v+1 := by omega
  have hb : c v=j+1 ↔ j=c v+4 := by omega
  have ne : c v+1≠c v+4 := by omega
  simp only [coreMark,fiber,ha,hb]
  by_cases h : v∈s <;> by_cases q : j=c v+1 <;> by_cases r : j=c v+4
  all_goals first | exact False.elim (ne (q.symm.trans r)) | simp [h,q,r,ne,ne.symm]

theorem core_free (E : I→I→Prop) [DecidableRel E] (w : V I) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4) (k : Fin 5) :
    energy (matrixOf E) (coreMark (fiber w s c) k)=0 := by
  let t := s.filter (fun v=>k=c v+1 ∨ k=c v+4)
  have ind : Independent E t := by
    intro i hi j hj e
    obtain ⟨inI,A⟩ := mem_filter.mp hi
    obtain ⟨inJ,B⟩ := mem_filter.mp hj
    have d := edges i inI j inJ e
    omega
  have same : coreMark (fiber w s c) k=shore w t := by
    funext v;rw [core_indicator];simp only [shore,t,mem_filter]
  rw [same];exact independent_energy E w t ind

theorem two_members (k l : I→Fin 5) (nd : ∀ v,k v≠l v) (v : I) :
    (univ.filter (fun j=>v∈labelSet k l j)).card=2 := by
  have same : univ.filter (fun j=>v∈labelSet k l j)={k v,l v} := by
    ext j;simp [labelSet]
  simp [same,nd v]

theorem labelled_profiles (w : V I) (s : Finset I) (c k l : I→Fin 5) (nd : ∀ v,k v≠l v) :
    ∃ S : Fin 5→Finset I,(∀ v,(univ.filter (fun j=>v∈S j)).card=2) ∧
      ∀ j,shore w (S j)=fun v=>marked (shore w sᶜ) k l j v+coreMark (fiber w s c) j v := by
  let K i := if i∈s then c i+1 else k i
  let L i := if i∈s then c i+4 else l i
  have diff i : K i≠L i := by
    by_cases h : i∈s
    · simp [K,L,h]
    · simp [K,L,h,nd i]
  refine ⟨labelSet K L,two_members _ _ diff,?_⟩
  intro j;funext v;rw [core_indicator]
  by_cases h : v∈s
  · simp [marked,shore,labelSet,K,L,h]
  · have ne := nd v
    by_cases hk : j=k v <;> by_cases hl : j=l v
    all_goals first | exact False.elim (ne (hk.symm.trans hl)) | simp [marked,shore,labelSet,K,L,h,hk,hl,ne,ne.symm]

end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.core_indicator
#print axioms SparseHalfSuite.Deletion.core_free
#print axioms SparseHalfSuite.Deletion.two_members
#print axioms SparseHalfSuite.Deletion.labelled_profiles
