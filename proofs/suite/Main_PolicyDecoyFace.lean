import Main_PolicyDecoyKernel
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def fullTip (p : Bool) : ℕ:=if p then 11 else 12
def idleTip (p : Bool) : ℕ:=if p then 12 else 11
def openedValue (g : Graph) (p : Bool) (i : ℕ):ℝ:=
  if i=fullTip p then vertexWeight g i else if i=idleTip p then 0 else vertexWeight g i/2
def openedState (g : Graph) (p : Bool) : State:=
  ⟨makeV g.units.size (fun i=>if i=fullTip p then SpectralReplay.get g.W i else
    if i=idleTip p then z else SpectralReplay.get (initial g).f i),
    (List.range 11).toArray, (List.range g.units.size).toArray.map (fun i=>decide (i=fullTip p))⟩

theorem opened_face (g : Graph) (p : Bool) (size : g.units.size=13)
    (same : g.units[11]! =g.units[12]!) (good : g.valid=true) : FaceState g (openedState g p) (openedValue g p) := by
  obtain ⟨mass,pos,_,_⟩:=valid_full_graph g good
  have face:=initial_face g mass pos
  let a:=fullTip p
  let b:=idleTip p
  have ineq : a≠b:=by cases p <;> decide
  have ha : a<g.units.size:=by rw [size];cases p <;> decide
  have hb : b<g.units.size:=by rw [size];cases p <;> decide
  have core (i : ℕ) (less : i<11) : i≠a ∧ i≠b:=by cases p <;> simp [a,b,fullTip,idleTip] <;> omega
  have w : vertexWeight g a=vertexWeight g b := by
    cases p <;> simp only [a,b,fullTip,idleTip,Bool.false_eq_true,if_false,if_true,vertexWeight] <;> rw [same]
  have flags (i : ℕ) (hi : i<g.units.size) : (openedState g p).high[i]! =decide (i=a) := by
    simp [openedState,a,getElem!_pos,hi]
  constructor
  · simp [openedState,makeV]
  · simp [openedState]
  · simpa [openedState] using List.nodup_range (n:=11)
  · intro i mem;have h : i<11:=by simpa [openedState] using mem
    omega
  · intro i hi
    change Encloses (SpectralReplay.get (makeV _ _) i) _
    rw [make_coord _ _ _ hi]
    change Encloses (if i=a then _ else if i=b then _ else _) (if i=a then _ else if i=b then _ else _)
    split
    · exact graph_weight_read g mass i hi
    · split
      · simpa [z] using whole 0
      · exact face.enclosed i hi
  · intro i mem;have h : i<11:=by simpa [openedState] using mem
    have hi : i<g.units.size:=by omega
    obtain ⟨aa,bb⟩:=core i h
    obtain ⟨lo,up,_⟩:=face.free i (by simpa [initial] using hi)
    change 0<(if i=a then _ else if i=b then _ else _) ∧ _ ∧ _
    simp only [openedValue,a,b] at aa bb ⊢
    simp [aa,bb,flags i hi,a,b,lo,up]
  · intro i hi off
    have coreOff : ¬i<11:=by simpa [openedState] using off
    have ends : i=a ∨ i=b:=by cases p <;> simp [a,b,fullTip,idleTip] <;> omega
    rw [flags i hi]
    rcases ends with rfl|rfl <;> simp [openedValue,a,b,ineq,Ne.symm ineq]
  · let A : Fin g.units.size:=⟨a,ha⟩
    let B : Fin g.units.size:=⟨b,hb⟩
    have point (i : Fin g.units.size) :
        openedValue g p i.val=vertexWeight g i.val/2+
        (if i=A then vertexWeight g a/2 else 0)-(if i=B then vertexWeight g b/2 else 0):=by
      by_cases ea : i=A
      · subst i;have n : A≠B:=fun h=>ineq (congrArg Fin.val h)
        simp [openedValue,A,B,a,b,n,ineq]
      · by_cases eb : i=B
        · subst i;simp [openedValue,A,B,a,b,Ne.symm ineq]
        · have e : i.val≠a:=fun h=>ea (Fin.ext h)
          have f : i.val≠b:=fun h=>eb (Fin.ext h)
          simp [openedValue,ea,eb,e,f,a,b] at *
    simp_rw [point]
    rw [sum_sub_distrib,sum_add_distrib,face.quota]
    simp [w]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.opened_face
