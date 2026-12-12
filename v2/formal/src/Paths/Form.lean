import Paths.Corrected

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


/- Uncentered coefficients, so that the same identity works in both
   ranges, including the scale-cleared polynomial specialization. -/
def phi (A B C D' : ℝ) :=
  A^2*(K.r-2*K.x) + 2*A*B*(K.r^2-2*K.z) + 2*A*C*(K.x-K.y-K.z) + 2*A*D'*(K.z-K.u)
  + B^2*(K.r*K.x-2*K.b) + 2*B*C*(K.r*K.x-K.b-K.c) + 2*B*D'*(K.c-K.m)
  + C^2*((K.y+K.z-K.a-3*K.b)/2) + 2*C*D'*((K.b+K.c-2*K.m)/2)
  + D'^2*((K.m-K.w₃+K.pent)/2)

def psi (j : ℝ) := 2*(K.m-K.w₃-K.pent)+2*j*(2*(K.b-K.c))+
    j^2*(2*(K.y-K.z-K.a+K.b))

theorem phi_eq (A B C D' : ℝ) : K.phi A B C D' =
    K.edge (fun i j k=>(A+B*K.d i+C*K.D j k+D'*K.P i j k)^2) := by
  calc
    _ = K.edge (fun i j k=>A^2*1 + 2*A*B*K.d i + 2*A*C*K.D j k + 2*A*D'*K.P i j k
      + B^2*K.d i^2 + 2*B*C*(K.d i*K.D j k) + 2*B*D'*(K.d i*K.P i j k)
      + C^2*K.D j k^2 + 2*C*D'*(K.D j k*K.P i j k) + D'^2*K.P i j k^2) := by
      simp only [phi,K.edge_add,K.edge_mul,K.e0,K.ei,K.ed,K.er,K.eii,K.eid,K.eir,K.edd,K.edp,K.err]
    _ = _ := by
      apply K.same_edge
      intro i j k
      ring

theorem psi_eq (J : ℝ) : K.psi J =
    K.edge (fun i j k=>(K.p i j-K.p i k+J*(K.d j-K.d k))^2) := by
  calc
    _ = K.edge (fun i j k=>(K.p i j-K.p i k)^2+
        2*J*((K.d j-K.d k)*(K.p i j-K.p i k))+ J^2*(K.d j-K.d k)^2) := by
      simp only [psi,K.edge_add,K.edge_mul,K.ppdiff,K.mixdiff,K.addiff]
    _ = _ := by
      apply K.same_edge
      intro i j k
      ring

theorem phi_nonneg (A B C D' : ℝ) : 0 ≤ K.phi A B C D' := by
  rw [K.phi_eq]
  exact K.edge_nonneg fun _ _ _=>sq_nonneg _

theorem psi_nonneg (J : ℝ) : 0 ≤ K.psi J := by
  rw [K.psi_eq]
  exact K.edge_nonneg fun _ _ _=>sq_nonneg _

theorem quadratic4 (X Y Z A B C D' E F : ℝ) :
    K.av (fun i=>X*K.d i^2+Y*K.d i^3+Z*(K.d i*K.e i)+A*K.d i^4+B*(K.d i^2*K.e i)+
      C*K.e i^2+D'*K.r^2+E*K.r*K.d i^2+F*K.r*K.e i)=
    X*K.x+Y*K.y+Z*K.z+A*K.a+B*K.b+C*K.c+D'*K.r^2+E*K.r*K.x+F*K.r*K.x := by
  simp only [K.av_add,K.av_const,K.av_mul,K.avg_e,x,y,z,a,b,c]

def Q₃ (X Y Z A B C t u v : ℝ) :=
  X*t^2+Y*(t*u)+Z*(t*v)+A*u^2+B*(u*v)+C*v^2

theorem quadratic3 (X Y Z A B C : ℝ) :
    K.av (fun i=>Q₃ X Y Z A B C (K.d i-K.r) (K.d i^2-K.r^2) (K.e i-K.r^2))=
      X*K.V+Y*(K.y-K.r*K.x)+Z*(K.z-K.r*K.x)+A*(K.a-2*K.r^2*K.x+K.r^4)+
        B*(K.b-2*K.r^2*K.x+K.r^4)+C*(K.c-2*K.r^2*K.x+K.r^4) := by
  have h := K.quadratic4 X Y Z A B C
    (X+K.r*(Y+Z)+K.r^2*(A+B+C)) (-Y-K.r*(2*A+B)) (-Z-K.r*(2*C+B))
  have g : K.av (fun i=>(-2*X*K.r-K.r^2*(Y+Z))*K.d i)=(-2*X*K.r-K.r^2*(Y+Z))*K.r :=
    K.av_mul _ _
  have H := congrArg (fun t=> t+K.av (fun i=>(-2*X*K.r-K.r^2*(Y+Z))*K.d i)) h
  dsimp only at H
  rw [g] at H
  rw [←g,←K.av_add] at H
  refine Eq.trans ?_ (Eq.trans H ?_)
  · apply K.eq_av
    intro i
    dsimp only [Q₃]
    ring
  · rw [g]
    unfold V
    ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.phi_eq
#print axioms L128.Paths.Kernel.psi_eq
#print axioms L128.Paths.Kernel.phi_nonneg
#print axioms L128.Paths.Kernel.psi_nonneg
#print axioms L128.Paths.Kernel.quadratic3
#print axioms L128.Paths.Kernel.quadratic4
