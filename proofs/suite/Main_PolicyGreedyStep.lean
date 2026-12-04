import Main_PolicyFlatTie
import Main_PolicyRealDirection
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def graphCost (g : Graph) (x : ℕ→ℝ) := SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)

def realChild (x : ℕ→ℝ) (U : Array ℕ) (d : V (Fin U.size)) (t : ℝ) (i : ℕ) :=
  x i+t*liftDirection U d i

structure CheaperStep (g : Graph) (m : ℕ) (p : Proposal) (s next : State) (x y : ℕ→ℝ) : Prop where
  endpoints : ∃ (d : V (Fin s.active.size)) (τ σ : ℝ) (l r : State),
    RealDirection g s m p x d ∧ (∑ i,d i)=0 ∧ 0<τ ∧ 0<σ ∧
    FaceState g l (realChild x s.active d τ) ∧ FaceState g r (realChild x s.active d (-σ)) ∧
    ((p.choosePlus=true ∧ next=l ∧ y=realChild x s.active d τ ∧ graphCost g y≤graphCost g (realChild x s.active d (-σ))) ∨
     (p.choosePlus=false ∧ next=r ∧ y=realChild x s.active d (-σ) ∧ graphCost g y<graphCost g (realChild x s.active d τ)))

theorem flat_policy_pair {g : Graph} {s : State} {m : ℕ} {p : Proposal} {out : Vec×Bool} {x : ℕ→ℝ} {d : V (Fin s.active.size)}
    (directionOk : direction g s m p=some out) (marked : out.2=true) (motion : RealDirection g s m p x d) :
    flatActive g s=true ∧ d=pairMotion s.active.size := by
  obtain ⟨_,_,_,branches⟩:=accepted_direction g s m p out directionOk
  have flat : flatActive g s=true := by
    rcases branches with a|b|c
    · exact a.1
    · rw [b.2.2.2] at marked;cases marked
    · rw [c.2.2.2] at marked;cases marked
  refine ⟨flat,?_⟩
  rcases motion with a|b|c
  · exact a.2
  · rw [flat] at b;simp at b
  · rw [flat] at c;simp at c

theorem cheaper_step (g : Graph) (s next : State) (m : ℕ) (p : Proposal) (x : ℕ→ℝ)
    (truth : FaceState g s x) (good : g.valid=true) (ok : advance g s m p=some next) :
    ∃ y : ℕ→ℝ,FaceState g next y ∧ CheaperStep g m p s next x y := by
  obtain ⟨out,l,r,dir,left,right,pick⟩:=decoded_advance g s next m p ok
  obtain ⟨d,enc,zero,law⟩:=real_direction_exists g s m p out x truth good dir
  let h:=liftDirection s.active d
  let τ:=rayTime s out.1 p.plus x (vertexWeight g) h
  let σ:=rayTime s (out.1.map Box.neg) p.minus x (vertexWeight g) (fun i=>-h i)
  obtain ⟨pt,ps,hl,hr⟩:=two_physical_endpoints g s x truth (valid_full_graph g good).1 out.1 d enc zero _ _ l r left right
  change FaceState g l (realChild x s.active d τ) at hl
  have minusEq : (fun i=>x i+σ*(-h i))=realChild x s.active d (-σ) := by
    funext i;unfold realChild;change x i+σ*(-h i)=x i+(-σ)*h i;ring
  change FaceState g r (fun i=>x i+σ*(-h i)) at hr
  rw [minusEq] at hr
  rcases pick with ⟨ch,rfl,how⟩|⟨ch,rfl,how⟩
  · refine ⟨_,hl,⟨d,τ,σ,_,_,law,zero,pt,ps,hl,hr,Or.inl ⟨ch,rfl,rfl,?_⟩⟩⟩
    rcases how with strict|⟨flag,same⟩
    · exact (strict_physical_child g _ _ _ _ hl hr good strict).le
    · obtain ⟨flat,pair⟩:=flat_policy_pair dir flag law
      have size:=(accepted_direction g s m p out dir).1
      have invariant (t : ℝ) : graphCost g (realChild x s.active d t)=graphCost g x := by
        rw [pair];exact flat_energy_constant g s x truth good size flat same t
      exact (invariant τ).le.trans (invariant (-σ)).ge
  · exact ⟨_,hr,⟨d,τ,σ,_,_,law,zero,pt,ps,hl,hr,Or.inr ⟨ch,rfl,rfl,strict_physical_child g _ _ _ _ hr hl good how⟩⟩⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.flat_policy_pair
#print axioms SparseHalfSuite.ReplayBounds.cheaper_step
