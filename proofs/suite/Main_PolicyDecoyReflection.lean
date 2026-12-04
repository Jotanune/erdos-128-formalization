import Main_PolicyDecoyFace
import Main_PolicyDecoySymmetry
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def tipValid (g : Graph) (size : g.units.size=13) (p : Bool) : Fin g.units.size:=
  ⟨fullTip p,by rw [size];cases p <;> decide⟩
def tipSwap (g : Graph) (size : g.units.size=13) (p : Bool):=
  Equiv.swap (tipValid g size p) (tipValid g size (!p))
def SwapGraph (g : Graph) (size : g.units.size=13) (p : Bool):Prop:=
  ∀ i j : Fin g.units.size,g.adj ((tipSwap g size p) i).val ((tipSwap g size p) j).val=g.adj i.val j.val
instance (g : Graph) (size : g.units.size=13) (p : Bool) : Decidable (SwapGraph g size p):=
  inferInstanceAs (Decidable (∀ _ _,_))

theorem opened_reflection (d : R2Replay.Data) (p : Bool) (size : d.graph.units.size=13)
    (pair : d.graph.units[11]! = d.graph.units[12]!) (adj : SwapGraph d.graph size p)
    (good : d.graph.valid=true)
    (v : V (Fin (openedState d.graph p).active.size)) (t : ℝ) (l : State)
    (face : FaceState d.graph l (realChild (openedValue d.graph p) (openedState d.graph p).active v t)) :
    physicalPotential d (realChild (openedValue d.graph p) (openedState d.graph p).active v (-t))=
      physicalPotential d (realChild (openedValue d.graph p) (openedState d.graph p).active v t) := by
  let g:=d.graph
  let a:=tipValid g size p
  let b:=tipValid g size (!p)
  let e:=tipSwap g size p
  let h:=liftDirection (openedState g p).active v
  let x:=openedValue g p
  let y:=realChild x (openedState g p).active v t
  let z:=realChild x (openedState g p).active v (-t)
  have ne : a≠b:=by intro he;have v:=congrArg Fin.val he;cases p <;> norm_num [a,b,tipValid,fullTip] at v
  have ea : e a=b:=Equiv.swap_apply_left _ _
  have eb : e b=a:=Equiv.swap_apply_right _ _
  have idle : b.val=idleTip p:=by cases p <;> rfl
  have hw : vertexWeight g a.val=vertexWeight g b.val:=by
    cases p <;> simp only [vertexWeight,a,b,tipValid,fullTip,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,g] <;> rw [pair]
  have weights (i : Fin g.units.size) : vertexWeight g (e i).val=vertexWeight g i.val := by
    by_cases aa : i=a
    · subst i;rw [ea,hw]
    by_cases bb : i=b
    · subst i;rw [eb,hw]
    rw [show e i=i from Equiv.swap_apply_of_ne_of_ne aa bb]
  have field (i j : Fin g.units.size) : fullAdj g (e i) (e j)=fullAdj g i j := by unfold fullAdj;rw [adj i j]
  have offa : h a.val=0:=lift_inactive _ _ (by cases p <;> simp [a,b,tipValid,fullTip,openedState])
  have offb : h b.val=0:=lift_inactive _ _ (by cases p <;> simp [a,b,tipValid,fullTip,openedState])
  have va : x a.val=vertexWeight g a.val:=by simp [x,openedValue,a,tipValid]
  have vb : x b.val=0:=by
    have off : b.val≠fullTip p:=fun H=>ne (Fin.ext H.symm)
    change (if b.val=fullTip p then _ else if b.val=idleTip p then _ else _)=0
    rw [if_neg off,if_pos idle]
  have mirror (i : Fin g.units.size) : z i.val=vertexWeight g (e i).val-y (e i).val := by
    change x i.val+(-t)*h i.val=vertexWeight g (e i).val-(x (e i).val+t*h (e i).val)
    by_cases aa : i=a
    · subst i;rw [ea,offa,offb,va,vb,hw];ring
    by_cases bb : i=b
    · subst i;rw [eb,offb,offa,vb,va];ring
    have out : e i=i:=Equiv.swap_apply_of_ne_of_ne aa bb
    have one : i.val≠fullTip p:=fun k=>aa (Fin.ext k)
    have two : i.val≠idleTip p:=fun k=>bb (Fin.ext (k.trans idle.symm))
    rw [out,show x i.val=vertexWeight g i.val/2 by simp [x,openedValue,one,two]];ring
  have swap:=potential_relabel d e field weights (fun i=>vertexWeight g i-y i) z mirror
  exact swap.trans (potential_complement d l y face good)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.opened_reflection
