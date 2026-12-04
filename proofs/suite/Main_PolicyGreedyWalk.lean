import Main_PolicyGreedyStep
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

inductive CheaperPath (g : Graph) (m : ℕ) : List Proposal → State → (ℕ→ℝ) → State → (ℕ→ℝ) → Prop where
  | nil (s x) : CheaperPath g m [] s x s x
  | cons {p ps s t u x y z} : CheaperStep g m p s t x y → CheaperPath g m ps t y u z → CheaperPath g m (p::ps) s x u z

theorem cheaper_walk (g : Graph) (m : ℕ) (ps : List Proposal) (s last : State)
    (x : ℕ→ℝ) (truth : FaceState g s x) (good : g.valid=true) (ok : walk g m ps s=some last) :
    ∃ y : ℕ→ℝ,FaceState g last y ∧ CheaperPath g m ps s x last y := by
  induction ps generalizing s x with
  | nil=>have eq : s=last := Option.some.inj ok;subst last;exact ⟨x,truth,.nil _ _⟩
  | cons p ps ih=>
    change (advance g s m p).bind (walk g m ps)=some last at ok
    cases step : advance g s m p with
    | none=>simp [step] at ok
    | some t=>
      obtain ⟨y,hy,first⟩:=cheaper_step g s t m p x truth good step
      obtain ⟨z,hz,rest⟩:=ih t y hy (by simpa [step] using ok)
      exact ⟨z,hz,.cons first rest⟩

def PhysicalPolicyCost (g : Graph) (m : ℕ) (ps : List Proposal) (num den : ℕ) : Prop :=
  ∃ (s : State) (x : ℕ→ℝ),CheaperPath g m ps (initial g) (fun i=>vertexWeight g i/2) s x ∧
    FaceState g s x ∧ graphCost g x=(num:ℝ)/den ∧ 1/50<(num:ℝ)/den

theorem accepted_policy_cost (g : Graph) (m : ℕ) (ps : List Proposal) (num den : ℕ)
    (pass : checked g m ps num den=true) : PhysicalPolicyCost g m ps num den := by
  unfold checked at pass;simp only [Bool.and_eq_true] at pass
  obtain ⟨good,test⟩:=pass
  cases path : walk g m ps (initial g) with
  | none=>simp [path] at test
  | some s=>
    have ending : terminal g s num den=true := by simpa [path] using test
    obtain ⟨mass,pos,_,_⟩:=valid_full_graph g good
    obtain ⟨x,hx,steps⟩:=cheaper_walk g m ps (initial g) s _ (initial_face g mass pos) good path
    exact ⟨s,x,steps,hx,terminal_real_energy g s x hx num den good ending⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.cheaper_walk
#print axioms SparseHalfSuite.ReplayBounds.accepted_policy_cost
