import Main_ForestPhysicalDegreeBox
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic

/-- On the right root the smooth branch is valid all the way to its left endpoint. -/
theorem right_shore_energy {x T : ℝ} (right : 3/8≤x) (level : 3/128≤T) (z : ℝ) :
    shoreJ T x z=(1-z)*4*T*(1-x)^2+z*(2/47+x*(1/2-x)/2-T):=by
  have corner : cutEnvelope (3/8)=3/128:=by norm_num [cutEnvelope,Completion.lowerEnvelope]
  have drop:=envelope_decreasing (x:=3/8) (by norm_num) right
  have formula : cutEnvelope x=x*(1/2-x)/2:=by
    rcases eq_or_lt_of_le right with eq|lt
    · subst x;norm_num [cutEnvelope,Completion.lowerEnvelope]
    · simp [cutEnvelope,not_le.mpr lt]
  rw [corner] at drop
  unfold shoreJ
  rw [min_eq_right (by linarith only [drop,level] : 2/47+cutEnvelope x-T≤2/47),formula]
  ring

/-- Variables are x, z, the cross density, the threshold, the cut cost and
the changing hinge. The other coordinates are derived from these variables. -/
abbrev RawTape:=Expr 6
def rawObs (ceiling : Option ℚ):Observations 6:=
  let x : RawTape:=.var 0
  let z : RawTape:=.var 1
  let L : RawTape:=.var 2
  let T : RawTape:=.var 3
  let y:=1-x
  let p:=1/(2*y)
  let j:=(1-z)*4*T*(.unary (.powNonnegative 2) y)+z*((.const (2/47):RawTape)+x*((1/2)-x)/2-T)
  let cap:RawTape:=match ceiling with | some c=>.const c | none=>.var 4
  ⟨2*(j/(.unary (.powNonnegative 2) y)),L,T,1-p,y,x/y,p,cap⟩

noncomputable def rawPoint (T x z i L hinge : ℝ):Fin 6→ℝ:=![x,z,L,T,i,hinge]

theorem raw_observes (ceiling : Option ℚ) (T x z i L J H D hinge : ℝ)
    (right : 3/8≤x) (level : 3/128≤T):
    TrueObservations (rawObs ceiling) (rawPoint T x z i L hinge) (cutAt T x z i L J H D)
      (ceiling.elim i (fun q=>(q:ℝ))):=by
  have energy:=right_shore_energy right level z
  cases ceiling <;> simp [rawObs,rawPoint,TrueObservations,cutAt,markedAmounts,CutAmounts.q,
    CutAmounts.h,CutAmounts.p,Expr.eval,UnaryOp.eval,BinaryOp.eval,energy,sub_eq_add_neg]

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.right_shore_energy
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.raw_observes
