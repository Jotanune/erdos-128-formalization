import Main_PolicyCorrectedWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem reflected_first_step (d : R2Replay.Data) (s n : State) (p : Proposal) (x : ℕ→ℝ)
    (face : FaceState d.graph s x) (mid : ∀ i∈s.active.toList,x i=vertexWeight d.graph i/2)
    (symmetry : ∀ (v : V (Fin s.active.size)) (t : ℝ) (l : State),FaceState d.graph l (realChild x s.active v t) →
      physicalPotential d (realChild x s.active v (-t))=physicalPotential d (realChild x s.active v t))
    (good : d.graph.valid=true) (ok : correctedAdvance d s p true=some n) :
    ∃ y,FaceState d.graph n y ∧ CorrectedStep d p s n x y := by
  obtain ⟨out,l,r,dir,left,right,pick,which⟩:=read_corrected_advance d ok
  obtain ⟨v,encl,zero,choice⟩:=corrected_motion d s p out x face good dir
  let h:=liftDirection s.active v
  let τ:=rayTime s out p.plus x (vertexWeight d.graph) h
  let σ:=rayTime s (out.map Box.neg) p.minus x (vertexWeight d.graph) (fun i=> -h i)
  let xl:=realChild x s.active v τ
  let xr:=realChild x s.active v (-σ)
  obtain ⟨pt,ps,hl,hraw⟩:=two_physical_endpoints d.graph s x face (valid_full_graph d.graph good).1 out v encl zero _ _ l r left right
  change FaceState d.graph l xl at hl
  change FaceState d.graph r (fun i=>x i+σ*(-h i)) at hraw
  have rightEq : (fun i=>x i+σ*(-h i))=xr:=by
    funext i;change x i+σ*(-h i)=x i+(-σ)*h i;ring
  have hr : FaceState d.graph r xr:=rightEq ▸ hraw
  have choose : (if p.choosePlus then physicalPotential d xl≤physicalPotential d xr else physicalPotential d xr≤physicalPotential d xl) := by
    simp only [pickPrice,if_true,Bool.and_eq_true,beq_iff_eq] at pick
    obtain ⟨ix,_,_,_,_,_⟩:=passed_endpoint _ _ _ _ _ left
    have mem : p.plus∈s.active.toList:=List.idxOf_lt_length_iff.mp (by simpa [indexOfSite] using ix)
    have time : τ=σ:=by
      have flip : upperHit s (out.map Box.neg) p.plus= !upperHit s out p.plus:=by simpa [←pick.1] using pick.2
      dsimp only [τ,σ,rayTime]
      rw [←pick.1,mid p.plus mem,flip]
      cases upperHit s out p.plus <;> simp <;> ring
    have tied : physicalPotential d xr=physicalPotential d xl:=by
      change physicalPotential d (realChild x s.active v (-σ))=physicalPotential d (realChild x s.active v τ)
      rw [←time];exact symmetry v τ l hl
    cases p.choosePlus <;> first | exact tied.le | exact tied.ge
  subst n
  cases ch : p.choosePlus
  · rw [ch] at choose;simp only [Bool.false_eq_true,if_false] at choose ⊢
    exact ⟨xr,hr,⟨v,τ,σ,l,r,choice,zero,pt,ps,hl,hr,Or.inr ⟨ch,rfl,rfl,choose⟩⟩⟩
  · rw [ch] at choose;simp only [if_true] at choose ⊢
    exact ⟨xl,hl,⟨v,τ,σ,l,r,choice,zero,pt,ps,hl,hr,Or.inl ⟨ch,rfl,rfl,choose⟩⟩⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.reflected_first_step
