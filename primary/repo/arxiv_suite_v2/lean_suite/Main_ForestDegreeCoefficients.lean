import Main_ForestArchivedDual
namespace SparseHalfSuite.Cuts.DirectPanels
open ForestArithmetic
noncomputable section

/-- Coefficients in the scalar degree, in increasing order. -/
structure LinearPrice where
  a : ℝ
  b : ℝ
structure DegreeQuadratic where
  c : ℝ
  b : ℝ
  a : ℝ
def LinearPrice.atDegree (l : LinearPrice) (d : ℝ):=l.a+l.b*d
def DegreeQuadratic.atDegree (p : DegreeQuadratic) (d : ℝ):=quadraticValue p.c p.b p.a d

def degreeIntercept (w : ForestRow) (o : ForestObservable) (high : Bool)
    (r L s qk p t C U z₀ z₁ : ℝ) : DegreeQuadratic:=
  let u:=w.B*(s-2*qk*p)+w.N*C
  let v:=(w.B+w.N)*qk
  let σ : ℝ:=if high then 1 else -1
  ⟨-w.a*r-w.B*r^2-w.e*L+u*z₀-v*z₀^2+(match o with | .residual=> -r*L | .absolute=>0)-U,
   w.a+2*w.B*r-w.N*t+u*z₁-2*v*z₀*z₁+(match o with | .residual=>L | .absolute=> -σ)-
     (if high then w.K else 0),-w.B-v*z₁^2⟩

def degreeSlope (w : ForestRow) (o : ForestObservable) (high : Bool) (r h : ℝ) : LinearPrice:=
  let σ : ℝ:=if high then 1 else -1
  match o with
  | .residual=>⟨w.e+r,w.N*h-1⟩
  | .absolute=>⟨w.e,w.N*h+2*σ⟩

/-- Low and high degree pieces have hinges (q,-1) and (0,0). On a
crossing piece take the actual hinge as constant, with its interval enclosure. -/
theorem intercept_coefficients (w : ForestRow) (o : ForestObservable) (high : Bool)
    (r L s q k p t C U z₀ z₁ d : ℝ) (hinge : max 0 (q-d)=z₀+z₁*d) :
    (degreeIntercept w o high r L s k p t C U z₀ z₁).atDegree d=
      w.fixedPart r L s q k p t C d+o.constant r L (if high then 1 else -1) d-
      (if high then w.K*d else 0)-U := by
  cases o <;> cases high <;>
    simp only [degreeIntercept,DegreeQuadratic.atDegree,quadraticValue,ForestRow.fixedPart,
      ForestObservable.constant,hinge,Bool.false_eq_true,if_false,if_true] <;> ring

theorem slope_coefficients (w : ForestRow) (o : ForestObservable) (high : Bool) (r h d : ℝ) :
    (degreeSlope w o high r h).atDegree d=o.coefficient w h r (if high then 1 else -1) d:=by
  cases o <;> rfl

def endpointPolynomial (f : DegreeQuadratic) (s e : LinearPrice) : DegreeQuadratic:=
  ⟨f.c+s.a*e.a,f.b+s.a*e.b+s.b*e.a,f.a+s.b*e.b⟩
theorem endpoint_coefficients (f : DegreeQuadratic) (s e : LinearPrice) (d : ℝ) :
    (endpointPolynomial f s e).atDegree d=f.atDegree d+s.atDegree d*e.atDegree d:=by
  unfold endpointPolynomial DegreeQuadratic.atDegree quadraticValue LinearPrice.atDegree;ring

def tailQuadratic (h t C k z₀ z₁ : ℝ):DegreeQuadratic:=
  ⟨C*z₀-k*z₀^2,h-t+C*z₁-2*k*z₀*z₁,-k*z₁^2⟩
theorem tail_coefficients (h t C k q z₀ z₁ d : ℝ) (hinge : max 0 (q-d)=z₀+z₁*d) :
    (tailQuadratic h t C k z₀ z₁).atDegree d=d*(h-t)+C*(max 0 (q-d))-k*(max 0 (q-d))^2:=by
  rw [hinge];unfold tailQuadratic DegreeQuadratic.atDegree quadraticValue;ring

theorem purchase_cubic_coefficients (f g : DegreeQuadratic) (s : LinearPrice) (h d : ℝ) :
    cubicValue (s.a*g.c) (h*f.c+s.b*g.c+s.a*g.b) (h*f.b+s.b*g.b+s.a*g.a)
      (h*f.a+s.b*g.a) d=d*h*f.atDegree d+s.atDegree d*g.atDegree d:=by
  unfold cubicValue DegreeQuadratic.atDegree quadraticValue LinearPrice.atDegree;ring
end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.intercept_coefficients
#print axioms SparseHalfSuite.Cuts.DirectPanels.slope_coefficients
#print axioms SparseHalfSuite.Cuts.DirectPanels.endpoint_coefficients
#print axioms SparseHalfSuite.Cuts.DirectPanels.tail_coefficients
#print axioms SparseHalfSuite.Cuts.DirectPanels.purchase_cubic_coefficients
