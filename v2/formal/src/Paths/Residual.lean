import Paths.High
import Paths.Coefficients

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def tri (V A G : ℝ) :=
  V^2*K.w₃+A^2*(3*(K.u-2*K.m+K.w₃)+6*(K.c-K.pent))+
  G^2*(3*(K.x-2*K.y-K.r*K.x+K.a+2*K.b)+6*(K.r^2-K.z-2*K.r*K.x+2*K.b+K.c))-
  2*V*A*(3*K.m)+2*V*G*(3*K.b)-2*A*G*(6*K.z+3*K.r*K.x-6*K.b-12*K.c+9*K.m)

def rebate (A S a b c : ℝ) :=
  a*(A^2*K.m-2*S*A*K.b+S^2*(K.y-K.a))-
  b*(A^2*(K.m-K.w₃)-2*S*A*(K.b-K.m)+S^2*(K.y-K.a-K.b))-
  c*(2*S*A*(K.b-K.c)+S^2*(K.r*K.x-K.b-K.y+K.a))

def target (h : Coefs) (t : ℝ) :=
  val t h.lx*K.x + val t h.ly*K.y + val t h.lz*K.z + val t h.lu*K.u + val t h.lrr*K.r^2

def charge (h : Coefs) (t : ℝ) :=
  val t h.t1 * tri K (val t h.V) (val t h.A) (val t h.G) -
  val t h.t2 * rebate K (val t h.A) (val t h.S) (val t h.U1) (val t h.U2) (val t h.U3) +
  val t h.t3*K.a

def eSym (h : Coefs) (t : ℝ) :=
  val t h.t4*K.phi (val t h.p0) (val t h.p1) (val t h.p2) (val t h.p3)
def eAnti (h : Coefs) (t : ℝ) := val t h.t5*K.psi (val t h.alt)

def residual (h : Coefs) (t : ℝ) :=
  val t h.cx*K.x+val t h.cy*K.y+val t h.cz*K.z+
  val t h.ca*K.a+val t h.cb*K.b+val t h.cc*K.c+val t h.cr*K.r+
  val t h.crr*K.r^2+val t h.crx*(K.r*K.x)

theorem identity (t : ℝ) (h : Coefs) :
    target K h t - charge K h t - eSym K h t - eAnti K h t =
    residual K h t + val t h.cm*K.m + val t h.ch*K.pent + val t h.cw*K.w₃ + val t h.cu*K.u := by
  unfold target charge eSym eAnti tri rebate Kernel.phi Kernel.psi residual
  have h24 : val t 24 = 24 := by rw [eval_nat]; norm_num
  norm_num [h24,Coefs.cx,Coefs.cy,Coefs.cz,Coefs.cu,Coefs.ca,Coefs.cb,Coefs.cc,
    Coefs.cm,Coefs.ch,Coefs.cw,Coefs.cr,Coefs.crr,Coefs.crx]
  ring

theorem cancelled (b : Bool) (t : ℝ) :
    target K (setup b) t - charge K (setup b) t - eSym K (setup b) t - eAnti K (setup b) t =
    residual K (setup b) t ∧ val t (missing (setup b))=0 := by
  have hh := cancellation b
  simp only [stripped,Bool.and_eq_true_iff] at hh
  obtain ⟨⟨⟨⟨hm,hc⟩,hw⟩,hu⟩,hr⟩ := hh
  refine ⟨?_,reflect hr _⟩
  rw [identity,reflect hm,reflect hc,reflect hw,reflect hu]
  ring

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.identity
#print axioms L128.Paths.Plan.cancelled
