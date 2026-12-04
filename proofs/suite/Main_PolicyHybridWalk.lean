import Main_PolicyHybridStart
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def startTrace (g : Graph) : List SpectralStart→State→Option State
  | [],s=>some s
  | p::ps,s=>(startProgram g s p).bind (startTrace g ps)

inductive StartPath (g : Graph) : List SpectralStart→State→(ℕ→ℝ)→State→(ℕ→ℝ)→Prop where
  | nil (s x) : StartPath g [] s x s x
  | cons {p ps s n last x y z} : StartStep g p s n x y → StartPath g ps n y last z → StartPath g (p::ps) s x last z

theorem starting_path (g : Graph) (ps : List SpectralStart) (s last : State) (x : ℕ→ℝ) (face : FaceState g s x)
    (good : g.valid=true) (ok : startTrace g ps s=some last) :
    ∃ y,FaceState g last y ∧ StartPath g ps s x last y := by
  induction ps generalizing s x with
  | nil=>have eq : s=last:=Option.some.inj ok;subst last;exact ⟨x,face,.nil _ _⟩
  | cons p ps ih=>
    change (startProgram g s p).bind _=some last at ok
    cases move : startProgram g s p with
    | none=>simp [move] at ok
    | some n=>
      obtain ⟨y,hy,step⟩:=start_step_real g p s n x face good move
      obtain ⟨z,hz,path⟩:=ih n y hy (by simpa [move] using ok)
      exact ⟨z,hz,.cons step path⟩

def hybridTail (d : R2Replay.Data) (corrected : Bool) (ps : List Proposal) (s : State) (a b : ℕ) : Bool:=
  if corrected then
    match correctedTrace d ps s false with
    | some n=> match R2Replay.minLeaf d.graph n with
      | some k=>decide (k*b=4*d.graph.units.toList.sum^2*a)
      | none=>false
    | none=>false
  else
    match walk d.graph 1 ps s with
    | some last=>terminal d.graph last a b
    | none=>false

def hybridBill (d : R2Replay.Data) (starts : List SpectralStart) (corrected : Bool) (ps : List Proposal) (a b : ℕ):Bool:=
  match startTrace d.graph starts (initial d.graph) with
  | none=>false
  | some s=>hybridTail d corrected ps s a b

def HybridCost (d : R2Replay.Data) (starts : List SpectralStart) (corrected : Bool) (ps : List Proposal) (c : ℝ) : Prop:=
  ∃ (s n : State) (x y : ℕ→ℝ),StartPath d.graph starts (initial d.graph) (fun i=>vertexWeight d.graph i/2) s x ∧
  FaceState d.graph s x ∧ FaceState d.graph n y ∧
  (if corrected then CorrectedPath d ps s x n y ∧ cheaperComplement d.graph y=c
   else CheaperPath d.graph 1 ps s x n y ∧ graphCost d.graph y=c)

theorem hybrid_cost (d : R2Replay.Data) (starts : List SpectralStart) (corrected : Bool) (ps : List Proposal) {a b : ℕ}
    (bp : 0<b) (good : d.graph.valid=true) (safe : CheckSpread d) (ok : hybridBill d starts corrected ps a b=true) :
    HybridCost d starts corrected ps ((a:ℝ)/b) := by
  obtain ⟨non,pos,_,_⟩:=valid_full_graph d.graph good
  unfold hybridBill at ok
  cases head : startTrace d.graph starts (initial d.graph) with
  | none=>simp [head] at ok
  | some s=>
    rw [head] at ok
    obtain ⟨x,sx,pre⟩:=starting_path d.graph starts _ s _ (initial_face d.graph non pos) good head
    cases corrected
    · cases tail : walk d.graph 1 ps s with
      | none=>simp [hybridTail,tail] at ok
      | some n=>
        have pass : terminal d.graph n a b=true:=by simpa [hybridTail,tail] using ok
        obtain ⟨y,ny,path⟩:=cheaper_walk d.graph 1 ps s n x sx good tail
        exact ⟨s,n,x,y,pre,sx,ny,path,(terminal_real_energy d.graph n y ny a b good pass).1⟩
    · cases tail : correctedTrace d ps s false with
      | none=>simp [hybridTail,tail] at ok
      | some n=>
        cases bill : R2Replay.minLeaf d.graph n with
        | none=>simp [hybridTail,tail,bill] at ok
        | some k=>
          have passed : k*b=4*d.graph.units.toList.sum^2*a:=by simpa [hybridTail,tail,bill] using ok
          obtain ⟨y,ny,path⟩:=corrected_walk_real d ps s n false x sx (fun h=>by contradiction) good safe tail
          refine ⟨s,n,x,y,pre,sx,ny,path,(two_leaf_costs d.graph n y ny k good bill).symm.trans ?_⟩
          have scalePos : (0:ℝ)<d.graph.units.toList.sum:=by exact_mod_cast Nat.pos_of_ne_zero non
          have denPos : (0:ℝ)<b:=by exact_mod_cast bp
          apply (div_eq_div_iff (by positivity) denPos.ne').mpr
          have eq : (k:ℝ)*b=4*(d.graph.units.toList.sum:ℝ)^2*a := by exact_mod_cast passed
          linarith only [eq]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.starting_path
#print axioms SparseHalfSuite.ReplayBounds.hybrid_cost
