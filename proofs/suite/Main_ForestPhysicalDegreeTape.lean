import Main_ForestBernsteinChoices
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

structure Observations (n : ℕ) where
  r : Expr n
  L : Expr n
  T : Expr n
  q : Expr n
  y : Expr n
  h : Expr n
  p : Expr n
  cap : Expr n

def Observations.input (d : Observations n) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (z₀ z₁ : Expr n):Input n:=
  let k:=4*d.T
  let s:=(d.r/2-k*(d.p*d.p))/d.q
  let t:=((d.T-d.cap+(d.y*d.y)*(d.r/2))/(d.y*d.y))/d.q
  let C:=(d.h*d.L+d.r/2-t-k*(d.p*d.p))/d.p
  let intercept:=match o with
    | .residual=>(.const J:Expr n)-d.r*((1/2)-d.L)
    | .absolute=>d.r*(.const H:Expr n)
  let U:=intercept-(.const w.B:Expr n)*(d.r*(s-d.r))-(.const w.K:Expr n)*(d.r/2)
  ⟨d.r,d.L,s,k,d.p,t,C,U,d.h,(.const (3673/10000):Expr n)/d.y,z₀,z₁⟩

def TrueObservations (d : Observations n) (v : Fin n→ℝ) (z : CutAmounts) (cap : ℝ):Prop:=
  d.r.eval v=z.r ∧ d.L.eval v=z.L ∧ d.T.eval v=z.t ∧ d.q.eval v=z.q ∧ d.y.eval v=z.y ∧
  d.h.eval v=z.h ∧ d.p.eval v=z.p ∧ d.cap.eval v=cap

theorem observation_sound (b : Observations n) (w : Multipliers) (o : ForestObservable) (J H : ℚ)
    (z₀ z₁ : Expr n) (v : Fin n→ℝ) (z : CutAmounts) (cap : ℝ) (physical : TrueObservations b v z cap)
    (jc : (J:ℝ)=z.J) (hc : (H:ℝ)=z.H) :
    let x:=b.input w o J H z₀ z₁
    x.r.eval v=z.r ∧ x.L.eval v=z.L ∧ x.s.eval v=dualSlope z ∧ x.k.eval v=4*z.t ∧
    x.p.eval v=z.p ∧ x.t.eval v=z.price cap ∧ x.C.eval v=z.slope cap ∧
    x.U.eval v=allowance o w.realRow z ∧ x.h.eval v=z.h ∧ x.α.eval v=(3673/10000)/z.y ∧
    x.z₀.eval v=z₀.eval v ∧ x.z₁.eval v=z₁.eval v:=by
  obtain ⟨r,L,T,q,y,h,p,ce⟩:=physical
  have four : (4:Expr n).eval v=(4:ℝ):=by change ((4:ℚ):ℝ)=4;norm_num
  have rat : (((3673/10000:ℚ):ℝ))=3673/10000:=by norm_num
  cases o <;>
    simp [Observations.input,r,L,T,q,y,h,p,ce,jc,hc,four,rat,dualSlope,CutAmounts.price,CutAmounts.slope,
      allowance,Multipliers.realRow,pow_two]

/-- Every checked branch uses the same cut parameters for both prices
and for the requested allowance, including when the cut-price cap is fixed. -/
theorem physical_choice (m : Method (n:=n)) (a : Choice) (w : Multipliers) (o : ForestObservable)
    (high : Bool) (b : Observations n) (J H : ℚ) (z₀ z₁ : Expr n) (box : Fin n→QInterval)
    (lo hi : ℚ) (v : Fin n→ℝ) (hv : BoxContains box v) (d : ℝ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ))
    (z : CutAmounts) (cap : ℝ) (physical : TrueObservations b v z cap) (jc : (J:ℝ)=z.J) (hc : (H:ℝ)=z.H)
    (ok : choiceCheck a m w o high (b.input w o J H z₀ z₁) box lo hi=true) :
    DegreeTests (degreeIntercept w.realRow o high z.r z.L (dualSlope z) (4*z.t) z.p (z.price cap)
      (z.slope cap) (allowance o w.realRow z) (z₀.eval v) (z₁.eval v))
      (tailQuadratic z.h (z.price cap) (z.slope cap) (4*z.t) (z₀.eval v) (z₁.eval v))
      (degreeSlope w.realRow o high z.r z.h) high d z.h ((3673/10000)/z.y):=by
  have checked:=choice_sound a m w o high _ box lo hi v hv d hd ok
  obtain ⟨r,L,s,k,p,t,C,U,h,α,zl,zu⟩:=observation_sound b w o J H z₀ z₁ v z cap physical jc hc
  rw [intercept_eval,tail_eval,slope_eval,r,L,s,k,p,t,C,U,h,α,zl,zu] at checked
  exact checked
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.observation_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.physical_choice
