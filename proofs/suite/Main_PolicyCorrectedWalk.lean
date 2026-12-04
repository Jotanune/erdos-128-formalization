import Main_PolicyCorrectedTrace
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

inductive CorrectedPath (d : R2Replay.Data) : List Proposal → State → (ℕ→ℝ) → State → (ℕ→ℝ) → Prop where
  | nil (s x) : CorrectedPath d [] s x s x
  | cons {p ps s t u x y z} : CorrectedStep d p s t x y → CorrectedPath d ps t y u z → CorrectedPath d (p::ps) s x u z

theorem corrected_walk_real (d : R2Replay.Data) (ps : List Proposal) (s last : State) (first : Bool)
    (x : ℕ→ℝ) (face : FaceState d.graph s x) (mid : first=true → x=fun i=>vertexWeight d.graph i/2)
    (good : d.graph.valid=true) (safe : CheckSpread d) (ok : correctedTrace d ps s first=some last) :
    ∃ y,FaceState d.graph last y ∧ CorrectedPath d ps s x last y := by
  induction ps generalizing s x first with
  | nil=>have eq : s=last:=Option.some.inj ok;subst last;exact ⟨x,face,.nil _ _⟩
  | cons p ps ih=>
    change (correctedAdvance d s p first).bind _=some last at ok
    cases move : correctedAdvance d s p first with
    | none=>simp [move] at ok
    | some t=>
      obtain ⟨y,hy,step⟩:=corrected_step_real d s t p first x face mid good safe move
      obtain ⟨u,hu,rest⟩:=ih t false y hy (fun v=>by contradiction) (by simpa [move] using ok)
      exact ⟨u,hu,.cons step rest⟩

def certificatePrice (d : R2Replay.Data) (ps : List Proposal) (a b : ℕ) : Bool:=
  match correctedTrace d ps (initial d.graph) true with
  | none=>false
  | some s=>match R2Replay.minLeaf d.graph s with
    | none=>false
    | some k=>decide (k*b=4*d.graph.units.toList.sum^2*a)

def OrientedPolicyCost (d : R2Replay.Data) (ps : List Proposal) (c : ℝ):Prop:=
  ∃ (s : State) (x : ℕ→ℝ),CorrectedPath d ps (initial d.graph) (fun i=>vertexWeight d.graph i/2) s x ∧
    FaceState d.graph s x ∧ min (graphCost d.graph x) (graphCost d.graph (fun i=>vertexWeight d.graph i-x i))=c

theorem certificate_oriented_cost (d : R2Replay.Data) (ps : List Proposal) {a b : ℕ} (bp : 0<b)
    (good : d.graph.valid=true) (safe : CheckSpread d) (pass : certificatePrice d ps a b=true) :
    OrientedPolicyCost d ps ((a:ℝ)/b) := by
  obtain ⟨mass,pos,_,_⟩:=valid_full_graph d.graph good
  unfold certificatePrice at pass
  cases trace : correctedTrace d ps (initial d.graph) true with
  | none=>simp [trace] at pass
  | some s=>
    cases bill : R2Replay.minLeaf d.graph s with
    | none=>simp [trace,bill] at pass
    | some k=>
      have check : k*b=4*d.graph.units.toList.sum^2*a:=by simpa [trace,bill] using pass
      obtain ⟨x,face,path⟩:=corrected_walk_real d ps _ _ true _ (initial_face d.graph mass pos) (fun _=>rfl) good safe trace
      refine ⟨s,x,path,face,(two_leaf_costs d.graph s x face k good bill).symm.trans ?_⟩
      have positive : (0:ℝ)<d.graph.units.toList.sum:=by exact_mod_cast Nat.pos_of_ne_zero mass
      have bp' : (0:ℝ)<b:=by exact_mod_cast bp
      apply (div_eq_div_iff (by positivity) bp'.ne').mpr
      have real : (k:ℝ)*b=4*(d.graph.units.toList.sum:ℝ)^2*a := by exact_mod_cast check
      linarith only [real]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.corrected_walk_real
#print axioms SparseHalfSuite.ReplayBounds.certificate_oriented_cost
