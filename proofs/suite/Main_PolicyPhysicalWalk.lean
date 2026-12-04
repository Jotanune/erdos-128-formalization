import Main_PolicyFaceUpdate
import Main_PolicyVelocityExistence
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem guard_prop {X : Type} (P : Prop) [Decidable P] (x : Option X) (y : X) :
    (do guard P; x)=some y ↔ P ∧ x=some y := by
  by_cases h : P <;> simp [guard,h,Alternative.failure,Option.bind]

theorem decoded_advance (g : Graph) (s next : State) (m : ℕ) (p : Proposal)
    (ok : advance g s m p=some next) :
    ∃ (out : Vec×Bool) (l r : State), direction g s m p=some out ∧ endpoint g s out.1 p.plus=some l ∧
      endpoint g s (out.1.map Box.neg) p.minus=some r ∧
      ((p.choosePlus=true ∧ next=l ∧ ((g.E l.f).hi<(g.E r.f).lo ∨ (out.2=true ∧ samePrice g s=true))) ∨
       (p.choosePlus=false ∧ next=r ∧ (g.E r.f).hi<(g.E l.f).lo)) := by
  cases h : direction g s m p with
  | none=>simp [advance,h] at ok
  | some out=>
    obtain ⟨v,f⟩:=out
    cases l : endpoint g s v p.plus with
    | none=>simp [advance,h,l] at ok
    | some left=>
      cases r : endpoint g s (v.map Box.neg) p.minus with
      | none=>simp [advance,h,l,r] at ok
      | some right=>
        refine ⟨⟨v,f⟩,left,right,rfl,l,r,?_⟩
        cases branch : p.choosePlus with
        | false=>
          right
          have passed : (do guard ((g.E right.f).hi<(g.E left.f).lo);pure right)=some next := by
            simpa only [advance,h,l,r,Bind.bind,Option.bind,branch,Bool.false_eq_true,if_false] using ok
          obtain ⟨cheap,equal⟩:=(guard_prop _ _ _).mp passed
          exact ⟨rfl,(Option.some.inj equal).symm,cheap⟩
        | true=>
          left
          have passed : (do guard (decide ((g.E left.f).hi<(g.E right.f).lo) || f && samePrice g s);pure left)=some next := by
            simpa only [advance,h,l,r,Bind.bind,Option.bind,branch,if_true] using ok
          obtain ⟨cheap,equal⟩:=(checked_guard _ _ _).mp passed
          exact ⟨rfl,(Option.some.inj equal).symm,by simpa using cheap⟩

theorem two_physical_endpoints (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (mass : g.units.toList.sum≠0) (v : Vec) (d : V (Fin s.active.size)) (read : VecTruth v d)
    (zero : (∑ i,d i)=0) (plus minus : ℕ) (l r : State) (left : endpoint g s v plus=some l)
    (right : endpoint g s (v.map Box.neg) minus=some r) :
    let h:=liftDirection s.active d
    let τ:=rayTime s v plus x (vertexWeight g) h
    let σ:=rayTime s (v.map Box.neg) minus x (vertexWeight g) (fun i=>-h i)
    0<τ ∧ 0<σ ∧ FaceState g l (fun i=>x i+τ*h i) ∧ FaceState g r (fun i=>x i+σ*(-h i)) := by
  let U:=s.active
  let h:=liftDirection U d
  have membership (k : Fin U.size) : labelAt U k∈U.toList := List.getElem_mem (l:=U.toList) (by exact k.isLt)
  have tangent : (∑ i : Fin g.units.size,h i.val)=0 := (lift_charge g U d (fun k=>truth.indices _ (membership k))).trans zero
  have value (k : ℕ) (hk : k<U.size) : h (U[k]!)=d ⟨k,hk⟩ := by
    rw [getElem!_pos U k hk];exact lift_active U truth.distinct d ⟨_,hk⟩
  have inactive (i : ℕ) (_ : i<g.units.size) (none : i∉U.toList) : h i=0 := lift_inactive U d none
  have a:=face_endpoint g s l v plus x h mass truth (fun k hk=>(value k hk).symm ▸ read.2 ⟨k,hk⟩) inactive tangent left
  have rev:=opposite_boxes v d read
  have b:=face_endpoint g s r _ minus x (fun i=>-h i) mass truth
    (fun k hk=>by change Encloses _ (-(h U[k]!));rw [value k hk];exact rev.2 ⟨k,hk⟩)
    (fun i hi none=>by change -h i=0;rw [inactive i hi none,neg_zero])
    (by rw [sum_neg_distrib,tangent,neg_zero]) right
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem advance_face (g : Graph) (s next : State) (m : ℕ) (p : Proposal)
    (x : ℕ→ℝ) (truth : FaceState g s x) (good : g.valid=true) (ok : advance g s m p=some next) :
    ∃ y : ℕ→ℝ,FaceState g next y := by
  obtain ⟨o,l,r,dir,left,right,pick⟩:=decoded_advance g s next m p ok
  obtain ⟨d,enc,zero⟩:=velocity_exists g s m p o x truth good dir
  obtain ⟨_,_,a,b⟩:=two_physical_endpoints g s x truth (valid_full_graph g good).1 o.1 d enc zero _ _ l r left right
  rcases pick with ⟨_,same,_⟩|⟨_,same,_⟩
  · exact ⟨_,same.symm ▸ a⟩
  · exact ⟨_,same.symm ▸ b⟩

theorem walk_face (g : Graph) (m : ℕ) (ps : List Proposal) (s next : State)
    (x : ℕ→ℝ) (truth : FaceState g s x) (good : g.valid=true) (ok : walk g m ps s=some next) :
    ∃ y : ℕ→ℝ,FaceState g next y := by
  induction ps generalizing s x with
  | nil=>have eq : s=next := Option.some.inj ok;exact ⟨x,eq ▸ truth⟩
  | cons p ps ih=>
    change (advance g s m p).bind (walk g m ps)=some next at ok
    cases step : advance g s m p with
    | none=>simp [step] at ok
    | some t=>
      obtain ⟨y,hy⟩:=advance_face g s t m p x truth good step
      exact ih t y hy (by simpa [step] using ok)

theorem checked_physical_cost (g : Graph) (m : ℕ) (ps : List Proposal) (num den : ℕ)
    (pass : checked g m ps num den=true) :
    ∃ (s : State) (x : ℕ→ℝ),walk g m ps (initial g)=some s ∧ FaceState g s x ∧
      SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)=(num:ℝ)/den ∧ 1/50<(num:ℝ)/den := by
  unfold checked at pass
  simp only [Bool.and_eq_true] at pass
  obtain ⟨good,test⟩:=pass
  cases path : walk g m ps (initial g) with
  | none=>simp [path] at test
  | some s=>
    have ending : terminal g s num den=true := by simpa [path] using test
    obtain ⟨mass,pos,_,_⟩:=valid_full_graph g good
    obtain ⟨x,hx⟩:=walk_face g m ps (initial g) s _ (initial_face g mass pos) good path
    exact ⟨s,x,rfl,hx,terminal_real_energy g s x hx num den good ending⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.guard_prop
#print axioms SparseHalfSuite.ReplayBounds.decoded_advance
#print axioms SparseHalfSuite.ReplayBounds.two_physical_endpoints
#print axioms SparseHalfSuite.ReplayBounds.advance_face
#print axioms SparseHalfSuite.ReplayBounds.walk_face
#print axioms SparseHalfSuite.ReplayBounds.checked_physical_cost

