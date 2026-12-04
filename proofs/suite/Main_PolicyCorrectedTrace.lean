import Main_PolicyCorrectedPair
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def pickPrice (d : R2Replay.Data) (s : State) (p : Proposal) (out : Vec) (l r : State) (opening : Bool) : Bool:=
  if opening then (p.plus==p.minus) && (upperHit s (out.map Box.neg) p.minus == !(upperHit s out p.plus))
  else if p.choosePlus then decide ((priceBox d l).hi<(priceBox d r).lo) else decide ((priceBox d r).hi<(priceBox d l).lo)

def correctedAdvance (d : R2Replay.Data) (s : State) (p : Proposal) (first : Bool) : Option State:=do
  let out←directionAt d s p
  let l←endpoint d.graph s out p.plus
  let r←endpoint d.graph s (out.map Box.neg) p.minus
  guard (pickPrice d s p out l r first)
  return if p.choosePlus then l else r

def correctedTrace (d : R2Replay.Data) : List Proposal→State→Bool→Option State
  | [],s,_=>some s
  | p::ps,s,first=>(correctedAdvance d s p first).bind (fun t=>correctedTrace d ps t false)

theorem read_corrected_advance (d : R2Replay.Data) {s n : State} {p : Proposal} {first : Bool}
    (ok : correctedAdvance d s p first=some n) :
    ∃ (out : Vec) (l r : State),directionAt d s p=some out ∧ endpoint d.graph s out p.plus=some l ∧
      endpoint d.graph s (out.map Box.neg) p.minus=some r ∧ pickPrice d s p out l r first=true ∧ n=(if p.choosePlus then l else r) := by
  unfold correctedAdvance at ok
  cases hd : directionAt d s p with
  | none=>simp [hd] at ok
  | some out=>
    cases hl : endpoint d.graph s out p.plus with
    | none=>simp [hd,hl] at ok
    | some l=>
      cases hr : endpoint d.graph s (out.map Box.neg) p.minus with
      | none=>simp [hd,hl,hr] at ok
      | some r=>
        have k:=ok
        simp only [hd,hl,hr,Option.bind_some] at k
        by_cases pick : pickPrice d s p out l r first=true
        · exact ⟨out,l,r,rfl,hl,hr,pick,by simpa [hd,hl,hr,pick] using k.symm⟩
        · simp [hd,hl,hr,pick] at ok;cases ok

structure CorrectedStep (d : R2Replay.Data) (p : Proposal) (s n : State) (x y : ℕ→ℝ) : Prop where
  endpoints : ∃ (v : V (Fin s.active.size)) (τ σ : ℝ) (l r : State),
    CorrectedChoice d s.active v ∧ (∑ i,v i)=0 ∧ 0<τ ∧ 0<σ ∧
    FaceState d.graph l (realChild x s.active v τ) ∧ FaceState d.graph r (realChild x s.active v (-σ)) ∧
    ((p.choosePlus=true ∧ n=l ∧ y=realChild x s.active v τ ∧ physicalPotential d y≤physicalPotential d (realChild x s.active v (-σ))) ∨
     (p.choosePlus=false ∧ n=r ∧ y=realChild x s.active v (-σ) ∧ physicalPotential d y≤physicalPotential d (realChild x s.active v τ)))

theorem corrected_step_real (d : R2Replay.Data) (s n : State) (p : Proposal) (first : Bool) (x : ℕ→ℝ)
    (face : FaceState d.graph s x) (mid : first=true → x=fun i=>vertexWeight d.graph i/2)
    (good : d.graph.valid=true) (safe : CheckSpread d) (ok : correctedAdvance d s p first=some n) :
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
    cases first
    · cases ch : p.choosePlus
      · simp only [pickPrice,ch,Bool.false_eq_true,if_false,decide_eq_true_eq] at pick
        exact (strict_corrected_child d r l xr xl hr hl good safe pick).le
      · simp only [pickPrice,ch,Bool.true_eq_false,if_false,if_true,Bool.false_eq_true,decide_eq_true_eq] at pick
        exact (strict_corrected_child d l r xl xr hl hr good safe pick).le
    · have eqx:=mid rfl
      simp only [pickPrice,if_true,Bool.and_eq_true,beq_iff_eq] at pick
      have times : τ=σ:=by
        dsimp only [τ,σ];rw [eqx,pick.1];apply equal_midpoint_times
        simpa [pick.1] using pick.2
      have mirror : xr=fun i=>vertexWeight d.graph i-xl i := by
        funext i;change x i+(-σ)*h i=vertexWeight d.graph i-(x i+τ*h i);rw [eqx,times];ring
      have tied : physicalPotential d xr=physicalPotential d xl:=mirror ▸ potential_complement d l xl hl good
      cases p.choosePlus <;> first | exact tied.le | exact tied.ge
  subst n
  cases ch : p.choosePlus
  · rw [ch] at choose;simp only [Bool.false_eq_true,if_false] at choose ⊢
    exact ⟨xr,hr,⟨v,τ,σ,l,r,choice,zero,pt,ps,hl,hr,Or.inr ⟨ch,rfl,rfl,choose⟩⟩⟩
  · rw [ch] at choose;simp only [if_true] at choose ⊢
    exact ⟨xl,hl,⟨v,τ,σ,l,r,choice,zero,pt,ps,hl,hr,Or.inl ⟨ch,rfl,rfl,choose⟩⟩⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.read_corrected_advance
#print axioms SparseHalfSuite.ReplayBounds.corrected_step_real
