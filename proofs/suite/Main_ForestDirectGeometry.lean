import Main_ForestDirectFormulas
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest
noncomputable section
variable (b : OuterRecord) (T x z i L : ℝ)
@[simp] theorem eval_yyE : yyE.eval (entries b T x z i L)=(1-x)^2:=rfl
@[simp] theorem eval_xyE : xyE.eval (entries b T x z i L)=x*(1-x):=rfl
@[simp] theorem eval_pE : pE.eval (entries b T x z i L)=1/(2*(1-x)):=rfl
@[simp] theorem eval_qE : qE.eval (entries b T x z i L)=1-1/(2*(1-x)):=rfl
@[simp] theorem eval_hE : hE.eval (entries b T x z i L)=x/(1-x):=rfl
@[simp] theorem eval_muE : muE.eval (entries b T x z i L)=shoreJ T x z/(1-x)^2:=rfl
@[simp] theorem eval_jE : jE.eval (entries b T x z i L)=shoreJ T x z:=rfl
@[simp] theorem eval_capE : capE.eval (entries b T x z i L)=(b.ih:ℝ):=rfl
@[simp] theorem eval_peakE : peakE.eval (entries b T x z i L)=(b.priceHi bandBottom:ℝ):=rfl
@[simp] theorem eval_tE : tE.eval (entries b T x z i L)=T:=rfl
@[simp] theorem eval_xE : xE.eval (entries b T x z i L)=x:=rfl
@[simp] theorem eval_yE : yE.eval (entries b T x z i L)=1-x:=rfl
@[simp] theorem eval_costE : costE.eval (entries b T x z i L)=i:=rfl
@[simp] theorem eval_densityE : densityE.eval (entries b T x z i L)=L:=rfl

def cutAt (T x z i L J H D : ℝ):CutAmounts:=
  let y:=1-x
  let j:=shoreJ T x z
  markedAmounts x y T (2*(j/y^2)) (i-j) L (i+x*y*L) J H D (3673/20000)

variable {T x z i L} (J H D : ℝ)
theorem cut_fields (xp : 0<x) (xh : x<1/2) :
    let a:=cutAt T x z i L J H D
    let u:=entries b T x z i L
    a.i=i ∧ sE.eval u=a.s ∧ sigmaE.eval u=a.s-a.r ∧
    leftE.eval u=max 0 (a.q-a.r) ∧ rE.eval u=a.r ∧
    directionE.eval u=4*(a.r-a.q)-(a.s-2*(4*a.t)*a.p) ∧ allowanceE.eval u=a.r*(a.s-a.r) := by
  intro a u
  let y:=1-x
  let j:=shoreJ T x z
  let q:=1-1/(2*y)
  have yp : 0<y:=by dsimp only [y];linarith
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by dsimp only [y];linarith))
  have norm : y^2*(2*(j/y^2))/2=j:=by field_simp
  have ss : sE.eval u=a.s:=by
    simp only [u,sE,tape_div,tape_mul,tape_sub,eval_jE,eval_tE,eval_yyE,eval_qE]
    change (j-T)/(y^2*q)=(2*(j/y^2)/2-T/y^2)/q;field_simp;ring
  have sig : sigmaE.eval u=a.s-a.r:=by
    simp only [u,sigmaE,tape_min,tape_div,tape_sub,tape_mul,eval0,eval1,eval2,eval4,eval8,eval_jE,eval_muE,eval_yyE,eval_qE,eval_tE]
    change min ((j*(1-2*q)-T)/(y^2*q)) ((j/y^2*(1-2*q)-T/y^2)/q)=(2*(j/y^2)/2-T/y^2)/q-2*(j/y^2)
    apply le_antisymm
    · apply (min_le_left _ _).trans;apply le_of_eq;field_simp;ring
    · apply le_min <;> apply le_of_eq <;> field_simp <;> ring
  have rr : rE.eval u=a.r:=by simp only [u,rE,eval0,eval1,eval2,eval4,eval8,tape_mul,eval_muE];rfl
  refine ⟨?_,ss,sig,?_,rr,?_,?_⟩
  · change i-j+y^2*(2*(j/y^2))/2=i;rw [norm];ring
  · simp only [leftE,tape_max,eval0,eval1,eval2,eval4,eval8,tape_sub,rr];rfl
  · simp only [directionE,tape_mul,eval0,eval1,eval2,eval4,eval8,tape_sub,rr,ss]
    change 4*(a.r-a.q)-(a.s-8*a.t*a.p)=_;ring
  · simp only [allowanceE,tape_mul,rr,sig]

end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_yyE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_xyE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_pE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_qE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_hE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_muE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_jE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_capE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_peakE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_tE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_xE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_yE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_costE
#print axioms SparseHalfSuite.Cuts.DirectPanels.eval_densityE
#print axioms SparseHalfSuite.Cuts.DirectPanels.cut_fields
