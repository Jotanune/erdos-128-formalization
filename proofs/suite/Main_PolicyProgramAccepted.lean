import Main_PolicyProgramBranch
import Main_PolicyProgramTangent
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem accepted_direction (g : Graph) (s : State) (m : ℕ) (p : Proposal) (out : Vec×Bool)
    (accepted : direction g s m p=some out) :
    2≤s.active.size ∧ 1≤m ∧ m≤4 ∧
    ((flatActive g s=true ∧ out=(makeV s.active.size (fun i=>if i==0 then one else if i==1 then one.neg else z),true)) ∨
     (flatActive g s=false ∧ s.active.size=2 ∧ m≠4 ∧ out=(#[one,one.neg],false)) ∨
     (flatActive g s=false ∧ (s.active.size≠2 ∨ m=4) ∧ (branchData g s m p).pass p=true ∧ out=((branchData g s m p).output,false))) := by
  rw [direction_branches] at accepted
  obtain ⟨header,next⟩:= (checked_guard _ _ _).mp accepted
  have limits : (2≤s.active.size ∧ 1≤m) ∧ m≤4 := by simpa using header
  refine ⟨limits.1.1,limits.1.2,limits.2,?_⟩
  cases h : flatActive g s with
  | true=>left;refine ⟨rfl,?_⟩;apply Option.some.inj;simpa only [h,if_true] using next.symm
  | false=>
    right
    by_cases small : s.active.size=2 ∧ m≠4
    · refine Or.inl ⟨rfl,small.1,small.2,?_⟩
      have choose : (s.active.size==2 && m != 4)=true := by simpa using small
      apply Option.some.inj
      simpa only [h,Bool.false_eq_true,if_false,choose,if_true] using next.symm
    · have skip : (s.active.size==2 && m != 4)=false := by simpa using small
      have accept : branchRun (branchData g s m p) p=some out := by simpa [h,skip] using next
      have cases' : s.active.size≠2 ∨ m=4 := by by_cases n : s.active.size=2 <;> tauto
      exact Or.inr ⟨rfl,cases',pass_and_output _ p out accept⟩

theorem valid_active_law (g : Graph) (U : Array ℕ) (good : g.valid=true)
    (valid : ∀ i : Fin U.size,U[i.val]!<g.units.size) :
    g.units.toList.sum≠0 ∧
    symm (fun i j : Fin U.size=>if g.adj U[i.val]! U[j.val]! then (1:ℝ) else 0) ∧
    ∀ i : Fin U.size,(g.adj U[i.val]! U[i.val]!)=false := by
  classical
  unfold Graph.valid at good
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.mem_range] at good
  obtain ⟨⟨⟨_,size⟩,positive⟩,edges⟩:=good
  have unitPos (i : ℕ) (h : i<g.units.size) : 0<g.units[i] := by
    have old : g.units.toList.all (· > 0)=true := by simpa using positive
    exact of_decide_eq_true (List.all_eq_true.mp old g.units[i] (List.getElem_mem (l:=g.units.toList) (by simpa using h)))
  have non : g.units.toList.sum≠0 := by
    intro hz
    obtain ⟨i,hi⟩ : ∃ i,i<g.units.size := ⟨0,size⟩
    have mem : g.units[i]∈g.units.toList := List.getElem_mem (l:=g.units.toList) (by simpa using hi)
    have z:=List.le_sum_of_mem mem
    exact (ne_of_gt ((unitPos i hi).trans_le z)) hz
  refine ⟨non,?_,?_⟩
  · intro i j
    have e:=(edges _ (valid i)).2 _ (valid j)
    change (if g.adj U[i.val]! U[j.val]! then (1:ℝ) else 0)=(if g.adj U[j.val]! U[i.val]! then 1 else 0)
    rw [e.1]
  · intro i
    have e:=(edges _ (valid i)).1.1
    simpa using e
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.accepted_direction
#print axioms SparseHalfSuite.ReplayBounds.valid_active_law

