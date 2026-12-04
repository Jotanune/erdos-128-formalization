import Main_PolicyVelocityExistence
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def RealDirection (g : Graph) (s : State) (m : ℕ) (p : Proposal) (x : ℕ→ℝ) (h : V (Fin s.active.size)) : Prop :=
  let U:=s.active
  let a:=realWeights g U
  let H:=activeReal g U
  let deg:=image H a
  let μ:=mobilityLaw m (fun i : Fin U.size=>x U[i.val]!) a deg
  ((flatActive g s=true ∨ (U.size=2 ∧ m≠4)) ∧ h=pairMotion U.size) ∨
  (m=4 ∧ flatActive g s=false ∧ ∃ (e : V (Fin U.size)) (lam b : ℝ),form (fullMass a) e e=1 ∧ lam<(p.alpha:ℝ)/scale ∧
    (∀ i,row (fullStiffness H a deg) e i=lam*row (fullMass a) e i) ∧ (fun i=>b*e i)≠0 ∧
    h=(fun i=>b*e i-a i*((∑ j,b*e j)/(∑ j,a j)))) ∨
  (m≠4 ∧ flatActive g s=false ∧ U.size≠2 ∧ ∃ (size : U.size=p.trial.size+1) (e : V (Fin p.trial.size)) (lam b : ℝ),
    form (massPencil (resizeV size μ)) e e=1 ∧ lam<(p.alpha:ℝ)/scale ∧
    (∀ i,row (stiffness (resizeM size H)) e i=lam*row (massPencil (resizeV size μ)) e i) ∧
    (fun i=>b*anchored e i)≠0 ∧ h=resizeV size.symm (fun i=>b*anchored e i))

theorem real_direction_exists (g : Graph) (s : State) (m : ℕ) (p : Proposal) (out : Vec×Bool)
    (x : ℕ→ℝ) (truth : FaceState g s x) (good : g.valid=true) (ok : direction g s m p=some out) :
    ∃ h : V (Fin s.active.size),VecTruth out.1 h ∧ (∑ i,h i)=0 ∧ RealDirection g s m p x h := by
  let U:=s.active
  have lm (i : Fin U.size) : U[i.val]!∈s.active.toList := by
    rw [getElem!_pos U i.val i.isLt];exact List.getElem_mem (l:=U.toList) (by exact i.isLt)
  have valid (i : Fin U.size) := truth.indices _ (lm i)
  obtain ⟨sz,_,_,cases'⟩:=accepted_direction g s m p out ok
  have pair:=pair_direction sz
  rcases cases' with ⟨flat,eq⟩|⟨flat,two,other,eq⟩|⟨flat,more,_,_⟩
  · rw [eq];exact ⟨_,pair.1,pair.2,Or.inl ⟨Or.inl flat,rfl⟩⟩
  · rw [eq]
    have same : pairArray s.active.size=#[one,one.neg] := by rw [two];decide +kernel
    exact ⟨_,same ▸ pair.1,pair.2,Or.inl ⟨Or.inr ⟨two,other⟩,rfl⟩⟩
  · by_cases full : m=4
    · subst m
      obtain ⟨e,lam,b,_,unit,low,eig,non,enc⟩:=accepted_full_mode g s p out good valid flat ok
      have total : (∑ i,realWeights g U i)≠0 := by
        have positive k : 0<realWeights g U k := by
          unfold realWeights
          rw [getElem!_pos g.units _ (valid k)]
          obtain ⟨gt,positive,_,_⟩:=valid_full_graph g good
          apply div_pos (by exact_mod_cast positive ⟨_,valid k⟩) (by exact_mod_cast Nat.pos_of_ne_zero gt)
        let first : Fin U.size:=⟨0,by change 0<s.active.size;omega⟩
        exact (sum_pos' (fun k _=>(positive k).le) ⟨first,mem_univ _,positive first⟩).ne'
      exact ⟨_,enc,full_tangent (realWeights g U) (fun i=>b*e i) total,Or.inr (Or.inl ⟨rfl,flat,e,lam,b,unit,low,eig,non,rfl⟩)⟩
    · have large:=more.resolve_right full
      obtain ⟨size,e,lam,b,_,unit,low,eig,non,enc⟩:=accepted_tangent_mode g s m p out x (fun k=>truth.enclosed _ (valid k)) good valid full flat large ok
      refine ⟨_,reverse_index size enc,?_,Or.inr (Or.inr ⟨full,flat,large,size,e,lam,b,unit,low,eig,non,rfl⟩)⟩
      rw [resize_sum,←mul_sum,anchored_zero,mul_zero]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.real_direction_exists
