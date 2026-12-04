import Main_ColoredWedgeLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.Wedge
open Cuts DegreeReduction CubicLaw
inductive WedgeRow where
  | tangent (floor : Bool) (k : Fin 5)
  | cubic
def Budget.coefficients (b : Budget):WedgeRow→ℚ×ℚ×ℚ
  | .tangent useFloor k=>
    let a:=b.sh*(k.val:ℚ)/10
    let m:=b.ql+b.bl*b.sh/(b.sh-a)^2
    let intercept:= -b.bl*a^2/(b.sh-a)^2
    if useFloor then (b.mh-(m*b.floor+intercept),0,-b.coeff)
    else (b.mh-(m*b.offset+intercept),-m*b.weight,-b.coeff)
  | .cubic=>((163/500)*b.qh-b.offset,-b.weight,0)

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
theorem Budget.cut_prices (p : Budget) (r : CutPrices) (ok : r.check=true) (pass : p.check r=true)
    (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w) (S : Finset I)
    (minimum : ∀ U,insideCost A w S≤ insideCost A w U) (cap : ∀ i,row A w i≤919/2500)
    {x₀ z L₀ : ℝ} (xp : 0<x₀) (small : x₀<1/2) (mass : value w S=x₀)
    (j : energy A (shore w Sᶜ)=shoreJ coloredThreshold x₀ z)
    (crossing : form A (shore w S) (shore w Sᶜ)=x₀*(1-x₀)*L₀)
    (dom : PriceDomain r.region x₀ z (insideCost A w S) L₀)
    (bad : (489/20000:ℝ)≤beta A w) (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (rule : WedgeRow):
    let X:=shore w S
    let Y:=shore w Sᶜ
    let ww:=∑ i,Y i*row A X i*row A X i
    let dw:=∑ i,Y i*row A Y i*row A X i
    let a:=p.coefficients rule
    0≤(a.1:ℝ)+(a.2.1:ℝ)*ww+(a.2.2:ℝ)*dw:=by
  intro X Y ww dw a
  let y₀:=1-x₀
  let ν (i:I):=Y i/y₀
  let q₀:=1-(1/2)/y₀
  let T₀:ℝ:=489/20000
  have yp : 1/2<y₀:=by dsimp only [y₀];linarith
  have y0 : 0<y₀:=by linarith
  have qp : 0<q₀:=sub_pos.mpr ((div_lt_one y0).mpr yp)
  obtain ⟨mx,law,right,split,mu,L,degree⟩:=normalized_wedge_law A tf w hw S minimum cap xp small mass crossing
  change energy A ν=energy A Y/y₀^2 at mu
  change average ν (fun i=>row A X i/x₀)=L₀ at L
  change (fun i=>y₀*ν i)=Y at right
  change (fun i=>X i+y₀*ν i)=w at split
  have jm : energy A Y=shoreJ coloredThreshold x₀ z:=j
  obtain ⟨qlo,qmin,qmax,bp,blo,shi,mhi,coef,e0,e1,k0,sp⟩:=p.physical r ok pass dom
  have qeq : 1-1/(2*y₀)=q₀:=by dsimp only [q₀];ring
  have sEq : (energy A ν-T₀/y₀^2)/q₀=(shoreJ coloredThreshold x₀ z-T₀)/(y₀^2*q₀):=by
    rw [mu,jm];ring
  have delta : (T₀-energy A X)/y₀^2/q₀-x₀/y₀*L₀=
      (T₀-insideCost A w S+shoreJ coloredThreshold x₀ z)/(y₀^2*q₀)-x₀/y₀*L₀:=by
    unfold insideCost
    change (T₀-energy A X)/y₀^2/q₀-_=(T₀-(energy A X+energy A Y)+shoreJ coloredThreshold x₀ z)/_-_
    rw [jm];ring
  have D0 : (0:ℝ)≤(919/2500)/2/y₀:=by positivity
  have test:=physical_wedge_rows A tf X ν (shore_nonneg hw S) law xp yp mx (by dsimp only [y₀];ring)
    (T:=T₀) (by norm_num [T₀]) (by rwa [split]) D0 degree bi tri
  dsimp only at test
  rw [right,L,qeq,sEq,delta,mu,jm] at test
  have individual (i:I):y₀*ν i=Y i:=congrFun right i
  simp only [individual] at test
  have bound (k:Fin 5):=
    test p.ql p.qh p.bl p.sh p.mh p.coeff p.offset p.weight p.floor ((p.sh:ℝ)*(k.val:ℝ)/10)
      qlo qmin qmax bp blo shi mhi coef e0 e1 k0
      (by positivity) (by
        have h : (k.val:ℝ)<10:=by exact_mod_cast (show k.val<10 by omega)
        nlinarith only [mul_lt_mul_of_pos_left h sp])
  cases rule with
  | cubic=>
    have h:=(bound 0).2.2
    change (p.offset:ℝ)+(p.weight:ℝ)*ww≤163/500*p.qh at h
    change 0≤(((163/500)*p.qh-p.offset:ℚ):ℝ)+((-p.weight:ℚ):ℝ)*ww+(0:ℚ)*dw
    push_cast
    linarith only [h]
  | tangent useFloor k=>
    have h:=bound k
    change 0≤((p.coefficients (.tangent useFloor k)).1:ℝ)+((p.coefficients (.tangent useFloor k)).2.1:ℝ)*ww+
      ((p.coefficients (.tangent useFloor k)).2.2:ℝ)*dw
    change _*(p.offset+p.weight*ww)+_≤(p.mh:ℝ)-p.coeff*dw ∧ _*p.floor+_≤(p.mh:ℝ)-p.coeff*dw ∧ _ at h
    cases useFloor <;> simp only [coefficients,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> linarith only [h.1,h.2.1]
end
end SparseHalfSuite.ColoredCuts.Wedge
#print axioms SparseHalfSuite.ColoredCuts.Wedge.Budget.cut_prices
