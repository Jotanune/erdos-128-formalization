import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as Q
import json
from pathlib import Path
w=Path(__file__).resolve().parent
def lit(x):return f"({x.numerator}/{x.denominator} : ℝ)"
def make(s,B,C,M,c):
  B,C,M,c=map(Q,(B,C,M,c));a,b=Q(1,3),Q(3,8)
  psi=lambda x:3*x*x/2-5*x/4+Q(9,32)
  ff=lambda x:M*(1-x)**2-C-psi(x)+B
  fcoeff=[ff(c),2*ff((c+b)/2)-(ff(c)+ff(b))/2,ff(b)];assert min(fcoeff)>0
  b0,b1,b2=map(lit,fcoeff);b3=lit(b);cc=lit(c)
  expr=f"({b0}*({b3}-x)^2+2*{b1}*(x-{cc})*({b3}-x)+{b2}*(x-{cc})^2)"
  msum=(M+Q(1,2))
  pR=lambda x:x*(C+x*(Q(1,2)-x)/2)
  assert M*(1-c)**2>=C and 4*msum*(M-C+B)>(2*M+Q(1,4))**2
  assert max(a*(C+psi(a)),b*(C+psi(b)))<B
  assert 4*Q(27,80)*(B-pR(Q(2,5)))>(Q(1,25)-C)**2
  K=4*B;gap=-(-(3+4*K)*M*M+(1+3*K)*M-K)/(1+K);assert gap>0
  L=f"""import AllCutFloor
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction
noncomputable section
private theorem dencap {{x j:ℝ}} (_lo:1/3≤x) (up:x<1/2) (jc:j≤{lit(C)}) (je:j≤{lit(C)}+cutEnvelope x-{lit(B)}) :
    j≤{lit(M)}*(1-x)^2 := by
  by_cases left:x≤{cc}
  · nlinarith only [jc,mul_nonneg (sub_nonneg.mpr left) (show 0≤2-x-{cc} by linarith)]
  by_cases mid:x≤3/8
  · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope] at je
    have cp : 0≤(x-{cc})*({b3}-x) := mul_nonneg (by linarith only [left]) (by linarith only [mid])
    have local_id : {expr} = ({b3}-{cc})^2*({lit(M)}*(1-x)^2-{lit(C)}-(3*x^2/2-5*x/4+9/32)+{lit(B)}) := by ring
    nlinarith only [je,local_id,cp,sq_nonneg ({b3}-x),sq_nonneg (x-{cc})]
  · rw [cutEnvelope,if_neg mid] at je
    nlinarith only [je,sq_nonneg (2*{lit(msum)}*x-(2*{lit(M)}+1/4))]
private theorem prcap {{x:ℝ}} (lo:1/3≤x) (_up:x<1/2) : x*({lit(C)}+cutEnvelope x)<{lit(B)} := by
  by_cases mid:x≤3/8
  · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope]
    have slack:=mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr mid))
      (show 0≤3/2*(x+1/3+3/8)-5/4 by linarith)
    nlinarith only [slack,mid,lo]
  · rw [cutEnvelope,if_neg mid]
    have square:=sq_nonneg ((27/40)*(x-2/5)+(1/25-{lit(C)}))
    have rem:=mul_nonneg (show 0≤x-3/8 by linarith only [mid]) (sq_nonneg (x-2/5))
    nlinarith only [square,rem]
theorem cut_floor_{s} {{I:Type}} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (sy:Symmetric E) (ir:Irreflexive E) (tf:TriangleFree E) {{w:V I}} (hw:capacities w)
    (bad:{lit(B)}≤beta (matrixOf E) w) (Z:Finset I) : {lit(C)} < insideCost (matrixOf E) w Z := by
  apply uniform_cut_floor E sy ir tf hw (M:={lit(M)}) (by norm_num) (by norm_num) (by norm_num) (fun _ _=>dencap) _ (fun _=>prcap) bad Z
  intro μ cap
  have g:=CheapCutTwoRoots.low_gap (T:={lit(B)}) (by norm_num) cap (by norm_num) {lit(gap)} (by norm_num)
  linarith only [g]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cut_floor_{s}
"""
  (w/("Floor"+s+".lean")).write_bytes(L.encode())
  return dict(B=str(B),floor=str(C),M=str(M),breakpoint=str(c),low_gap=str(gap),density_Bernstein=list(map(str,fcoeff)),price_reserve=str(4*Q(27,80)*(B-pR(Q(2,5)))-(Q(1,25)-C)**2))
entries=[("2397",".02397",".03992498",".101",".371"),("2390",".0239",".0397498",".1008",".3715"),("2375",".02375",".0393742",".1003",".3726")]
res=[make(*row) for row in entries]
(w/"uniform_floor_numeric.json").write_text(json.dumps(res,indent=2),"utf8")
